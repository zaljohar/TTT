"""Run in a headless Chromium against the generated site or the offline HTML."""
import argparse
import os
from pathlib import Path
import re
import shutil
import xml.etree.ElementTree as ET

from playwright.sync_api import expect, sync_playwright

ROOTS = {
    "direct": "Direct.end_to_end",
    "quotient": "Direct.nf_consistent",
    "zfc": "ZF.zfc_proves_con_nf",
    "assembly": "ZF.Code.Route.zfc_con_nf",
    "joint": "ZF.end_to_end",
    "prop87": "ZF.TypeCardinal.agreement",
    "types": "Direct.ttt_exact_cardinality",
}


def check(page, url):
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    if url.startswith("file:"):
        page.context.set_offline(True)
        page.on("requestfailed", lambda req: errors.append(req.url[:120]))
    loc = page.locator
    node = lambda name: loc(f'#canvas svg [data-key="{name}"]')
    title = loc("#details h1")

    def view(name):
        b = loc(f'nav [data-mode="{name}"]')
        b.click()
        expect(b).to_have_attribute("aria-pressed", "true")

    page.goto(url)
    direct = ROOTS["direct"]
    expect(title).to_have_text(direct, timeout=45000)
    pins = page.evaluate("() => [AUDIT.sha, AUDIT.zfc]")
    for i, (slug, name) in enumerate(ROOTS.items()):
        loc("#route").select_option(slug)
        expect(title).to_have_text(name)
        expect(node(name)).to_be_visible()
        expect(loc("#canvas .edge").first).to_be_visible()
        expect(loc("#result")).to_be_visible()
        if os.environ.get("SCREENSHOTS"):
            page.screenshot(path=f"{os.environ['SCREENSHOTS']}/{slug}.png")
        pin = pins[int(i >= 2)]
        assert re.fullmatch("[a-f0-9]{40}", pin), pin
        folder = "" if i < 2 else "zfc/"
        source = loc("#details a.source").first.get_attribute("href")
        assert source.startswith(f"https://github.com/zaljohar/TTT/blob/{pin}/{folder}"), source
        assert re.search(r"\.lean#L[1-9]\d*$", source), source

    loc("#route").select_option("direct")
    expect(title).to_have_text(direct)
    numbered = loc("#canvas .trace text").first
    distance = int(numbered.text_content().strip().split()[0])
    numbered.click()
    expect(page).to_have_url(re.compile("#path/"))
    expect(loc("#canvas .edge")).to_have_count(distance)
    view("overview")
    view("deps")
    loc("#filter").select_option("theorems")
    child = node("Direct.nat_models")
    expect(child).to_be_visible()
    child.click()
    expect(title).to_have_text("Direct.nat_models")
    view("users")
    expect(node(direct)).to_be_visible()
    view("overview")
    view("foundation")
    for axiom in ("Classical.choice", "propext", "Quot.sound"):
        expect(node(axiom)).to_be_visible()
    loc('#details [data-name="Quot.sound"][data-action="path"]').first.click()
    expect(title).to_have_text("Quot.sound")
    expect(node(direct)).to_be_visible()
    loc("#plus").click()
    expect(loc("#fit")).to_have_text("125%")
    loc("#fit").click()
    expect(loc("#fit")).to_have_text("100%")
    with page.expect_download() as download:
        loc("#save").click()
    svg = ET.parse(download.value.path()).getroot()
    assert svg.tag == "{http://www.w3.org/2000/svg}svg"
    assert {direct, "Quot.sound"} <= {item.get("data-key") for item in svg.iter()}
    loc("#audit").click()
    expect(loc("#modal")).to_be_visible()
    expect(loc("#modal article")).to_contain_text("4.36")
    page.keyboard.press("Escape")

    page.goto(url + "#zfc/overview")
    expect(title).to_have_text(ROOTS["zfc"])
    loc("#search").fill("ZF.Beth.zfc_con_nf")
    loc("#search").press("Enter")
    expect(title).to_have_text("ZF.Beth.zfc_con_nf")
    expect(node("ZF.Beth.zfc_con_nf")).to_be_visible()
    expect(loc("#route")).to_have_value("zfc")
    expect(page).to_have_url(re.compile(r"#zfc/deps/ZF\.Beth\.zfc_con_nf$"))
    page.reload()
    expect(title).to_have_text("ZF.Beth.zfc_con_nf", timeout=45000)
    page.set_viewport_size({"width": 390, "height": 844})
    expect(loc("#route")).to_be_visible()
    loc("#route").select_option("prop87")
    expect(title).to_have_text(ROOTS["prop87"])
    expect(node(ROOTS["prop87"])).to_be_visible()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    if os.environ.get("SCREENSHOTS"):
        page.screenshot(path=f"{os.environ['SCREENSHOTS']}/mobile.png")
    assert not errors, errors
    print("PASS seven routes, source pins, dependencies, reverse lookup, axioms, SVG,"
          " zoom, audit, search, deep link and mobile layout", url)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", default="site/TTT-Proof-Explorer.html")
    arg = parser.parse_args().target
    if not arg.startswith(("file:", "https:", "http:")):
        arg = Path(arg).resolve(strict=True).as_uri()
    with sync_playwright() as pw:
        exe = os.environ.get("CHROMIUM") or shutil.which("chromium") or shutil.which("google-chrome")
        browser = pw.chromium.launch(executable_path=exe)
        check(browser.new_page(viewport={"width": 1440, "height": 930}), arg.split("#")[0])
        browser.close()
