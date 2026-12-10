"""Download the two mathematical archives and check their published SHA-256 digests."""
import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.request import urlopen


BASE = ("https://raw.githubusercontent.com/titoreinaldo/open-math-agents/refs/heads/"
        "handoff/monostable-polyhedron-2026-12-10/research/handoffs/monostable-polyhedron/archives")
FILES = {
    "research": ("Monostable-research-handoff.zip", 11340124, "0c54af79ff73e5753de351942fbca7ca28d355462db33ce7891c3335a3358027"),
    "edges": ("Reshetov-edge-certificate.zip", 22791885, "63d655bb85b1d8f4c82a1dc17cbdb2f7fb95e99a2e3a2aba7783af120de2edb7"),
}
PART = 3000000


def fetch(label, dest):
    name, size, expected = FILES[label]
    dest.mkdir(parents=True, exist_ok=True)
    target = dest / name
    if target.exists():
        if target.stat().st_size != size or sha256(target.read_bytes()).hexdigest() != expected:
            raise FileExistsError(f"Different file already exists at {target}")
        print(f"Verified {name}")
        return
    digest = sha256()
    temp = None
    try:
        with NamedTemporaryFile(dir=dest, prefix=name+".", suffix=".part", delete=False) as out:
            temp = Path(out.name)
            for i, start in enumerate(range(0, size, PART), 1):
                with urlopen(f"{BASE}/{name}.{i:03}", timeout=60) as response:
                    data = response.read()
                if len(data) != min(PART, size-start):
                    raise ValueError(f"Part {i} has an unexpected length")
                out.write(data)
                digest.update(data)
        if digest.hexdigest() != expected:
            raise ValueError(f"Checksum mismatch for {name}")
        temp.replace(target)
        print(f"Downloaded and verified {name}")
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", choices=["both", *FILES], nargs="?", default="both")
    parser.add_argument("--dest", type=Path, default=Path("."))
    args = parser.parse_args()
    for item in (FILES if args.archive == "both" else (args.archive,)):
        fetch(item, args.dest)

