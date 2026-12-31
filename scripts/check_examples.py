# /// script
# requires-python = ">=3.11"
# ///
"""Run every ```python block in docs/*.md on its own. Run: uv run scripts/check_examples.py"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ran = failed = 0
for path in sorted((ROOT / "docs").glob("*.md")):
    text = path.read_text(encoding="utf-8")
    for number, code in enumerate(re.findall(r"^```python\n(.*?)^```", text, re.M | re.S), 1):
        ran += 1
        try:
            result = subprocess.run([sys.executable, "-B", "-c", code], cwd=ROOT,
                                    capture_output=True, text=True, timeout=60)
            error = result.returncode and result.stderr
        except subprocess.TimeoutExpired:
            error = "timed out"
        if error:
            failed += 1
            print(f"{path.name} block {number}:\n{error}")
print(f"{ran} examples run, {failed} failed")
sys.exit(bool(failed))
