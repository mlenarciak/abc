const {chromium}=require("playwright");
const {strict:assert}=require("assert");
const {pathToFileURL}=require("url");
const path=require("path");
(async ()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME||"/usr/bin/google-chrome",headless:true,args:["--disable-dev-shm-usage","--disable-gpu","--disable-background-networking"]});
 try {
 for(const mode of ["desktop","mobile"]){
  const desk=mode==="desktop";
  const page=await browser.newPage({viewport:desk?{width:1280,height:840}:{width:386,height:810}});
  await page.context().setOffline(true);
  page.setDefaultTimeout(15000);
  const logs=[], net=[];
  page.on("pageerror",e=>logs.push(e.message));
  page.on("request",r=>{if(!r.url().startsWith("file:"))net.push(r.url());});
  page.on("console",a=>{if(a.type()==="error")logs.push(a.text());});
  const file=pathToFileURL(path.resolve(process.argv[2]||"atlas.html")).href;
  await page.goto(file);
  await page.waitForSelector("#detail .name",{timeout:20000});
  if(process.env.ATLAS_SCREENSHOTS) await page.screenshot({path:path.join(process.env.ATLAS_SCREENSHOTS,"atlas-"+mode+".png")});
  const tx=x=>page.locator(x).first().textContent();
  const scope=s=>page.selectOption("#scope",s);
  const endpoint=s=>page.selectOption("#target",s);
  const search=s=>page.fill("#q",s);
  const noOverflow=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false);
  assert((await tx("#counts")).includes("9,989"));
  assert.equal(await tx(".name"),"IntegerABC.integer_abc");
  assert((await tx("#detail .intro")).includes("rad(abc)"));
  assert((await page.locator("#detail .refs a").first().getAttribute("href")).includes("/lean/IntegerABC.lean#L"));
  assert((await tx("#detail pre")).includes("theorem integer_abc"));
  await noOverflow();
  const guide=await page.evaluate(()=>{
    const seen=new Set(roots), todo=[...roots];
    let edges=0;
    while(todo.length){
      const i=todo.pop();
      if(!notes.has(i) || D[i][2]!=="theorem") throw Error("Missing step");
      for(const x of featured.filter(k=>D[i][5].includes(k))){
        edges++;
        if(!seen.has(x)){todo.push(x);seen.add(x);}
      }
    }
    return [seen.size,edges,notes.size];
  });
  assert.equal(guide[0],26);
  assert.equal(guide[0],guide[2]);
  assert(guide[1]>=25);
  for(const name of ["Remove signs","Separate large and small sums","Exponentiate",
    "Choose the parameters","Bound the radical","Supply the polynomial theorem",
    "Apply the budget","Find the contradiction","Rule out the example",
    "Apply the tensor obstruction"]){
    await page.locator("#detail .guide a",{hasText:name}).click();
    assert((await tx("#detail .intro")).length>24);
    await noOverflow();
  }
  assert.equal(await tx(".name"),"OAI.NumberTheory.ABC.DigitTransport.Price.obstruction");
  await page.click("#reset");
  assert.equal(await tx(".name"),"IntegerABC.integer_abc");
  await page.click("#next"); assert((await tx("#counts")).includes("31–60"));
  await page.click("#prev");
  await endpoint("2");
  assert((await tx("#counts")).includes("9,980"));
  assert.equal(await tx(".name"),"IntegerABC.classicalABCInt");
  await search("WideBuild");
  assert((await tx("#counts")).includes("1–1 of 1"));
  assert.equal(await tx(".name"),"ABCHeight.Shift.Setup.wideBuild");
  assert((await tx("#detail pre")).includes("theorem wideBuild"));
  assert((await page.locator("#detail .refs a").first().getAttribute("href")).includes("/lean/Proof/ShiftTarget.lean#L"));
  await noOverflow();
  await page.click("#hits .hit");
  const anchor=page.url();
  assert(anchor.includes("#d="));
  const shortest=page.locator("summary",{hasText:"Shortest path"}).first();
  if(!await shortest.evaluate(v=>v.parentElement.open)) await shortest.click();
  const firstOnPath=page.locator("#detail details ol li a").first();
  assert.equal(await firstOnPath.textContent(),"IntegerABC.classicalABCInt");
  await firstOnPath.click();
  assert.equal(await tx(".name"),"IntegerABC.classicalABCInt");
  await page.goBack();
  await page.waitForFunction(()=>document.querySelector(".name")?.textContent==="ABCHeight.Shift.Setup.wideBuild");
  await page.click("#reset");
  await endpoint("4");
  await search("integer_abc_power");
  assert.equal(await tx("#counts"),"No matches");
  await search("IntegerDirect.lean");
  assert((await tx("#counts")).includes("1–"));
  await search("</script><img src=x>");
  assert.equal(await tx("#counts"),"No matches");
  await page.click("#reset");
  await scope("skip");
  assert((await tx("#counts")).includes("of 62"));
  assert(await page.isDisabled("#target"));
  await search("OAI/NumberTheory/ABC/Seed.lean");
  assert.equal(await tx(".name"),"OAI.NumberTheory.ABC.Seed");
  assert((await page.locator("#detail .refs a").last().getAttribute("href")).includes("github.com/openai/math/blob/0a7d702"));
  await page.locator("#detail summary").first().click();
  await noOverflow();
  await search(""); await scope("mt");
  assert((await tx("#counts")).includes("5,324")); await noOverflow();
  await scope("pa"); await endpoint("3"); await search("integer_abc_power");
  assert.equal(await tx(".name"),"IntegerABC.integer_abc_power");
  await page.locator("#detail a",{hasText:"View full source module"}).click();
  assert((await tx("#detail pre")).includes("theorem integer_abc_power"));
  await page.click("#how");
  assert(await page.locator("#method").evaluate(x=>x.open));
  await noOverflow();
  assert.deepEqual(logs,[]); assert.deepEqual(net,[]);
  console.log(mode,"pass offline");
  await page.close();
 }
 } finally {await browser.close();}
})().catch(err=>{console.error(err);process.exitCode=1;});
