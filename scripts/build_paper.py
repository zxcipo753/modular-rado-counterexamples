"""Compile the editable manuscript using Tectonic."""
import os
import subprocess
from pathlib import Path

if __name__ == "__main__":
    paper = Path(__file__).resolve().parents[1] / "paper"
    subprocess.run([os.environ.get("TECTONIC", "tectonic"), "manuscript.tex"], cwd=paper, check=True)
