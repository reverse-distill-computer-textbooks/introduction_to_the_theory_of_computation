# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf"]
# ///
"""Regenerate data/textbooks.json from docs/ and the local, ignored textbooks/.

Run: uv run scripts/build_textbook_map.py
Stores only page numbers, never book text.

Third edition: section pages come from the PDF bookmarks (printed page + 24).
Second edition: no bookmarks; printed pages from its contents pages plus the
offset seen in the running heads, which drops from 17 to 10 across the scan.
First edition: no text layer; printed pages from its contents pages + 14.
"""
import re
from pathlib import Path

from textbook_map import slug, write

ROOT = Path(__file__).resolve().parents[1]
EDITIONS = [
    {"label": "1st edition, 1997 (scan)", "type": "pdf", "file": "Sipser_1st_Ed_1997.pdf"},
    {"label": "2nd edition, 2006", "type": "pdf", "file": "Sipser_2nd_Ed_2005.pdf"},
    {"label": "3rd edition, 2013", "type": "pdf", "file": "Sipser_3rd_Ed_2012.pdf"},
]
# section: (1st edition file page, 2nd edition file page, 3rd edition file page)
PAGES = {
    "0": (15, 18, 25), "0.1": (15, 18, 25), "0.2": (17, 20, 27), "0.3": (31, 34, 41), "0.4": (35, 38, 45),
    "1": (45, 47, 55), "1.1": (45, 47, 55), "1.2": (61, 63, 71), "1.3": (77, 79, 87), "1.4": (91, 93, 101),
    "2": (105, 115, 125), "2.1": (106, 116, 126), "2.2": (115, 125, 135), "2.3": (129, 139, 149),
    "2.4": (None, None, 154),
    "3": (139, 152, 189), "3.1": (139, 152, 189), "3.2": (150, 163, 200), "3.3": (156, 169, 206),
    "4": (165, 179, 217), "4.1": (166, 180, 218), "4.2": (173, 187, 225),
    "5": (185, 201, 239), "5.1": (186, 202, 240), "5.2": (197, 213, 251), "5.3": (203, 220, 258),
    "6": (211, 230, 269), "6.1": (211, 230, 269), "6.2": (218, 237, 276), "6.3": (225, 245, 284),
    "6.4": (227, 246, 285),
    "7": (239, 259, 299), "7.1": (239, 259, 299), "7.2": (248, 268, 308), "7.3": (255, 276, 316),
    "7.4": (262, 283, 323), "7.5": (274, 295, 335),
    "8": (291, 314, 355), "8.1": (293, 316, 357), "8.2": (295, 319, 360), "8.3": (297, 320, 361),
    "8.4": (308, 331, 372), "8.5": (311, 334, 375), "8.6": (314, 337, 378),
    "9": (319, 345, 387), "9.1": (320, 346, 388), "9.2": (332, 358, 400), "9.3": (335, 361, 403),
    "10": (347, 375, 417), "10.1": (347, 375, 417), "10.2": (349, 378, 420), "10.3": (362, 390, 432),
    "10.4": (368, 397, 439), "10.5": (380, 409, 451), "10.6": (386, 415, 457),
}

SUMMARY = re.compile(r"exam|practice|cheat sheet|mistakes|pitfalls|outcomes|classification|closure prop|big-picture", re.I)
sections = {}
for path in sorted((ROOT / "docs").glob("[0-9][0-9]-*.md")):
    chapter = str(int(path.name[:2]))
    notes = re.sub(r"^```.*?^```", "", path.read_text(encoding="utf-8"), flags=re.M | re.S)
    entries = {"": list(PAGES[chapter])}
    current = chapter
    for heading in re.findall(r"^## (.+)$", notes, re.M):
        # "8.4–8.6 ..." starts at 8.4; an unnumbered topic stays in the section it follows.
        number = re.match(rf"{chapter}\.\d+", heading)
        if number:
            current = number[0] if number[0] in PAGES else chapter
        entries[slug(heading)] = [None] * len(EDITIONS) if SUMMARY.search(heading) else list(PAGES[current])
    sections[path.stem[:2]] = entries

write(ROOT, EDITIONS, sections)
