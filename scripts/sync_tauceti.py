#!/usr/bin/env python3
"""Sync verbatim transitive TauCeti dependencies into vendor/TauCeti/."""
import hashlib
import json
import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT.parent / "integral_arc/.lake/packages/TauCeti"
VENDOR = ROOT / "vendor/TauCeti"
UPSTREAM_REV = "f98bd9c3c208db35fc8f57a4d28b8c152fb83008"

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(TauCeti(?:\.[A-Za-z0-9_']+)+)", re.MULTILINE)


def mod_to_rel(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")


def scan_tauceti_imports(path: Path) -> set[str]:
    text = path.read_text(encoding="utf-8")
    return set(IMPORT_RE.findall(text))


def main() -> None:
    roots: set[str] = set()
    for p in [ROOT / "ExactCategoriesProjectiveInjective.lean", ROOT / "Solution.lean", *(ROOT / "ExactCategoriesProjectiveInjective").rglob("*.lean")]:
        if p.is_file():
            roots |= scan_tauceti_imports(p)

    # Always include at least one tiny module if roots is empty so Lake builds cleanly
    closure: set[str] = set()
    queue = list(roots)
    while queue:
        mod = queue.pop()
        if mod in closure:
            continue
        src = UPSTREAM / mod_to_rel(mod)
        if not src.is_file():
            raise SystemExit(f"Missing upstream TauCeti module: {mod} ({src})")
        closure.add(mod)
        for dep in scan_tauceti_imports(src):
            if dep not in closure:
                queue.append(dep)

    target_dir = VENDOR / "TauCeti"
    if target_dir.exists():
        shutil.rmtree(target_dir)
    target_dir.mkdir(parents=True, exist_ok=True)

    sha256_map: dict[str, str] = {}
    for mod in sorted(closure):
        rel = mod_to_rel(mod)
        src = UPSTREAM / rel
        dst = VENDOR / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        sha256_map[rel.as_posix()] = hashlib.sha256(dst.read_bytes()).hexdigest()

    upstream_json = {
        "repository": "https://github.com/TauCetiProject/TauCeti",
        "rev": UPSTREAM_REV,
        "sha256": sha256_map,
    }
    (VENDOR / "upstream.json").write_text(json.dumps(upstream_json, indent=2) + "\n", encoding="utf-8")
    print(f"Synced {len(closure)} TauCeti modules to {VENDOR}")


if __name__ == "__main__":
    main()
