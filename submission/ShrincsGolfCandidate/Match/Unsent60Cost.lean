-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.UnsentTab60
import ShrincsGolfCandidate.Match.UnsentBud60Sign
import ShrincsGolfCandidate.Match.Unsent0Law

-- Elaborate one cost calculation at a time to limit memory use.
set_option Elab.async false

/-! # Stopped search costs, before the winning reread
The two top moments and three HT list moments use plain Merkle reduction.
The F bound must account for shared guards and the delayed twin test.
-/
namespace Next60.Cost


/-! HT 1 has a deep left half and a mixed right half. The shallow
portion skips one four-bit match. Each mixed join uses the deep row
on the left and the appropriate shorter branch on the right. -/
namespace Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def outU1 := zeroRow rate 3 9 t0 t0
def outU2 := zeroRow rate 9 66 outU1 outU1
def outU3 := tailRow rate 4 66 73 outU2 outU2

def gU4 := grid Nat.mul rate 73 outU3 outU3
def startU4 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 20450806669153960835000624 + x*(0 + x*(45120008684628198354796157 + x*(0 + x*(5568845511694243343792854 + x*(127913710724253594069163 + x*(47479326435905720682553 + x*(101973793224423838237 + x*(21118939045464138791 + x*(0 + x*(530761770783212))))))))))
  let v := 0 + x*(42078671200032338381360124 + x*(0 + x*(5168954174206820522506604 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(110066403494084212)))))))))
  S + 2059881423224 + (a - v) / d
def hullU4 : Hull :=
  (.fork 88 (.ray 18457090708082745317 2686563095631 32413001104073)
    (.fork 98 (.ray 18457330329705706848 2517374098121 28657174477830)
    (.ray 18457574708353425295 2358839946918 30539993534613)))
def outU4 := row (curve 4 80 startU4 hullU4) 107

def gU5 := grid Nat.mul rate 107 outU4 outU4
def startU5 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 24929485530873958314622947 + x*(0 + x*(69667209204733921064841977 + x*(8108106623431551268721470 + x*(10212897508653060348715777 + x*(845417756149926922862335 + x*(82472362462099277036110 + x*(1281955077296957599858 + x*(22373865483006469392 + x*(0 + x*(161914050385281))))))))))
  let v := 0 + x*(44049609875859902393998143 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(1229001760359081)))))))))
  S + 12907609141725 + (a - v) / d
def outU5 := row startU5 149

def gU6 := grid Nat.mul rate 149 outU5 outU5
def startU6 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 50077743083910014733393046 + x*(0 + x*(156754821919375064696299223 + x*(27217120476330073482649089 + x*(23547010578027737320604257 + x*(2023825547642073365530428 + x*(176509488224159784312043 + x*(2685191924653330727676 + x*(42045309979419578606 + x*(0 + x*(273544950894068))))))))))
  let v := 0 + x*(80069406814534209674789586 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3495116109143025)))))))))
  S + 29843995734399 + (a - v) / d
def hullU6 : Hull :=
  (.fork 252 (.fork 197 (.fork 173 (.ray 18503594642778471489 1860156893552 42530132527638)
    (.ray 18504460816573335722 1702628539555 44533376284355))
    (.fork 223 (.ray 18505354595202145106 1558440556147 53698426965411)
    (.ray 18506304186421923177 1426463207106 41381469114482)))
    (.fork 321 (.fork 286 (.ray 18507282934858359575 1305662428509 34820882371736)
    (.ray 18508165469303351806 1208383950128 36283568168259))
    (.fork 360 (.ray 18509081867432404038 1118353212166 39067310569260)
    (.ray 18510046160114554591 1035030221171 29292772986161))))
def outU6 := row (curve 5 155 startU6 hullU6) 388

def gU7 := grid Nat.mul rate 388 outU6 outU6
def startU7 (_ : ℕ) := 18542489277264171623
def hullU7ll : Hull :=
  (.fork 6 (.fork 3 (.ray 18545526519046983244 17745971670742 649180656338603)
    (.ray 18547703096742155273 11785895144233 674552652024575))
    (.fork 10 (.ray 18550661055638339778 7572063317441 695328541097451)
    (.fork 16 (.ray 18554186295257527219 5084880305198 225176281772618)
    (.ray 18557052518544762220 3689548220173 157079784517592))))
def hullU7lr : Hull :=
  (.fork 78 (.fork 38 (.ray 18560139277867619357 2706882194744 155730287810656)
    (.fork 55 (.ray 18563338675208962672 2030359476894 195863532443969)
    (.ray 18566744949388501050 1556983231375 102417851417963)))
    (.fork 102 (.ray 18569964924367976152 1234258306851 72855112522853)
    (.fork 123 (.ray 18571780906969767208 1092861851638 83123708434088)
    (.ray 18573549235777812912 978426445020 103066924607096))))
def hullU7l := Hull.fork 25 hullU7ll hullU7lr
def hullU7rl : Hull :=
  (.fork 205 (.fork 180 (.ray 18575527262447748240 875973762721 67636787381121)
    (.ray 18578016113209180421 767090488002 70522878613393))
    (.fork 240 (.ray 18580528235336169566 671741371517 46403812365953)
    (.fork 284 (.ray 18582664923131817281 601402200215 53608196932982)
    (.ray 18584949116444250566 538428362104 50322192469925))))
def hullU7rr : Hull :=
  (.fork 519 (.fork 388 (.ray 18587114797334691680 487410132184 40302261608222)
    (.fork 456 (.ray 18589643758151526922 436372595662 34478243685684)
    (.ray 18591782179488176694 399418155441 34588894976773)))
    (.fork 610 (.ray 18594279929329129557 361571695777 44097188005504)
    (.fork 743 (.ray 18596956313609884093 327311338772 36101862283785)
    (.ray 18601413913223673701 280355533790 27982058968523))))
def hullU7r := Hull.fork 332 hullU7rl hullU7rr
def hullU7 := Hull.fork 149 hullU7l hullU7r
def outU7 := row (curve 7 1 startU7 hullU7) 837

def gU8 := grid Nat.mul rate 837 outU7 outU7
def startU8 (_ : ℕ) := 18682577323763670506
def hullU8ll : Hull :=
  (.fork 11 (.fork 4 (.ray 18689122608748729987 13899959922805 881451463206790)
    (.fork 7 (.ray 18693938886503310526 8930282796285 823863031444954)
    (.ray 18698505750074437754 6131110257848 1034230129319510)))
    (.fork 17 (.ray 18703975065268602942 4351351489729 532663492593322)
    (.fork 25 (.ray 18709177602456230350 3192422260867 293338639529376)
    (.ray 18714866932031744558 2316395896002 188927740984269))))
def hullU8lrl : Hull :=
  (.fork 60 (.ray 18720869380912550348 1718354086026 222485175123344)
    (.fork 87 (.ray 18726960853967775088 1317721579826 238238916096864)
    (.ray 18733632263532786750 1021735222122 102684693648307)))
def hullU8lrr : Hull :=
  (.fork 222 (.fork 169 (.ray 18740888137663659568 792233260886 89431576278570)
    (.ray 18748248951946422608 621114240930 113021876691530))
    (.fork 266 (.ray 18752944533997293410 537926918756 110932027376278)
    (.ray 18756432733086909649 486956202590 61451821603019)))
def hullU8lr := Hull.fork 124 hullU8lrl hullU8lrr
def hullU8l := Hull.fork 40 hullU8ll hullU8lr
def hullU8rl : Hull :=
  (.fork 517 (.fork 371 (.ray 18761267138432873166 426427693359 53031171066228)
    (.fork 435 (.ray 18765092433322906180 386021972496 53674437362191)
    (.ray 18769975953462141361 341799350503 70236245797365)))
    (.fork 592 (.ray 18773769011550394224 312853894736 77327070225059)
    (.fork 699 (.ray 18779227164433327394 277013397274 40916648634197)
    (.ray 18783419418377053193 253554373651 39729278161362))))
def hullU8rrl : Hull :=
  (.fork 952 (.ray 18788910965161347268 227004267793 47649623796328)
    (.fork 1071 (.ray 18792991833446925743 210091297584 51937296862614)
    (.ray 18798430671880772930 190184311105 32389112795702)))
def hullU8rrr : Hull :=
  (.fork 1610 (.fork 1428 (.ray 18802887191078711559 176014614565 31839176980400)
    (.ray 18808951788741827087 159336529406 32522826645898))
    (.fork 1971 (.ray 18813841024980832615 147465149183 29734106018025)
    (.ray 18823058756601902995 129135275581 29173638137532)))
def hullU8rr := Hull.fork 1233 hullU8rrl hullU8rrr
def hullU8r := Hull.fork 812 hullU8rl hullU8rr
def hullU8 := Hull.fork 313 hullU8l hullU8r
def outU8 := row (curve 8 1 startU8 hullU8) 2229

def gU9 := grid Nat.mul rate 2229 outU8 outU8
def startU9 (_ : ℕ) := 19011293276578525243
def hullU9llll : Hull :=
  (.fork 3 (.ray 19020968065364153901 15940545598443 1322844149170589)
    (.ray 19029447400512509940 9798058141542 1291710717051774))
def hullU9lllr : Hull :=
  (.fork 10 (.ray 19039755903515486983 6294941175684 1294634903480667)
    (.ray 19048462653654757743 4567558647761 1271200862403518))
def hullU9lll := Hull.fork 6 hullU9llll hullU9lllr
def hullU9llrl : Hull :=
  (.fork 23 (.ray 19058484989785175134 3314183789568 766913265884017)
    (.ray 19068595986959099679 2458535376649 533885440439966))
def hullU9llrr : Hull :=
  (.fork 52 (.ray 19080389040921215092 1764270651744 244299318753925)
    (.ray 19094342332624541746 1238358931813 211249414151203))
def hullU9llr := Hull.fork 33 hullU9llrl hullU9llrr
def hullU9ll := Hull.fork 15 hullU9lll hullU9llr
def hullU9lrll : Hull :=
  (.fork 103 (.ray 19103670325383671743 992595661998 236165788962252)
    (.ray 19114862265975611044 778199214286 260927048861244))
def hullU9lrlr : Hull :=
  (.fork 196 (.ray 19126736581921496134 616897359754 112242723927998)
    (.ray 19140081077649382196 483650149840 105395683382670))
def hullU9lrl := Hull.fork 142 hullU9lrll hullU9lrlr
def hullU9lrrl : Hull :=
  (.fork 370 (.ray 19153406397470097650 387665504986 140912489347000)
    (.ray 19168022120113476639 310729860843 82286586817506))
def hullU9lrrrl : Hull :=
  (.ray 19182473165367252690 254633910260 62443800472445)
def hullU9lrrrr : Hull :=
  (.fork 857 (.ray 19199036489908295651 206369627205 78889560655690)
    (.ray 19208530666316561235 184760315682 65970643823857))
def hullU9lrrr := Hull.fork 671 hullU9lrrrl hullU9lrrrr
def hullU9lrr := Hull.fork 503 hullU9lrrl hullU9lrrr
def hullU9lr := Hull.fork 272 hullU9lrl hullU9lrr
def hullU9l := Hull.fork 75 hullU9ll hullU9lr
def hullU9rlll : Hull :=
  (.fork 1152 (.ray 19217390705390706858 167253540540 46734877489161)
    (.ray 19224744745071124885 154792302802 41726562301139))
def hullU9rllr : Hull :=
  (.fork 1501 (.ray 19235487757413622462 138583739857 47641795511499)
    (.ray 19243408105056386444 128258547796 61815489671706))
def hullU9rll := Hull.fork 1296 hullU9rlll hullU9rllr
def hullU9rlrl : Hull :=
  (.fork 2006 (.ray 19255405127055842961 114828379063 38494862871400)
    (.ray 19262980108173345103 107455087928 33522647980894))
def hullU9rlrr : Hull :=
  (.fork 2550 (.ray 19274626390957622848 97273290743 35699717727813)
    (.ray 19282769267806570321 91027236430 46166087573724))
def hullU9rlr := Hull.fork 2235 hullU9rlrl hullU9rlrr
def hullU9rl := Hull.fork 1742 hullU9rll hullU9rlr
def hullU9rrll : Hull :=
  (.fork 3248 (.ray 19294241261962775960 83318547570 33475857996888)
    (.ray 19303142109931624744 77968546872 27257937087173))
def hullU9rrlr : Hull :=
  (.fork 4022 (.ray 19312644076217772909 72962077216 29872376141593)
    (.ray 19323832001458036709 67526032113 35421977641038))
def hullU9rrl := Hull.fork 3708 hullU9rrll hullU9rrlr
def hullU9rrrl : Hull :=
  (.fork 5046 (.ray 19332223520254433665 63892913006 24901474622945)
    (.ray 19346202374633792204 58482108438 23066362767713))
def hullU9rrrrl : Hull :=
  (.ray 19355306491060640259 55335581700 28494491009306)
def hullU9rrrrr : Hull :=
  (.fork 7412 (.ray 19364958262921125507 52358348285 22806929242080)
    (.ray 19391569597876784880 45345868937 22550231157007))
def hullU9rrrr := Hull.fork 6329 hullU9rrrrl hullU9rrrrr
def hullU9rrr := Hull.fork 5655 hullU9rrrl hullU9rrrr
def hullU9rr := Hull.fork 4506 hullU9rrl hullU9rrr
def hullU9r := Hull.fork 2904 hullU9rl hullU9rr
def hullU9 := Hull.fork 987 hullU9l hullU9r
def outU9 := row (curve 9 1 startU9 hullU9) 8758
def faceU9 := curve 9 1 startU9 hullU9
def outU10 := zeroRow rate 9 73 outU1 outU1

def gU11 := grid Nat.mul rate 73 outU10 outU10
def startU11 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 26166686853085473596307893 + x*(0 + x*(47623916150039404393781029 + x*(0 + x*(4189057611380980572907578 + x*(0 + x*(23369044348507433571051 + x*(227185202781006423969 + x*(2417792952983394246 + x*(47553048781059676)))))))))
  let v := 0 + x*(56588766784884272485724607 + x*(0 + x*(13879553047690638802333705 + x*(0 + x*(129030950316418003384794 + x*(0 + x*(0 + x*(0 + x*(0 + x*(139722190114007))))))))))
  S + 8767403035758 + (a - v) / d
def hullU11 : Hull :=
  (.fork 94 (.ray 18450833245654619196 1950511137683 27617063441593)
    (.fork 105 (.ray 18451011788941157615 1827675748277 30207691620729)
    (.ray 18451200183938288429 1712576040353 32110278878241)))
def outU11 := row (curve 4 80 startU11 hullU11) 107

def gU12 := grid Nat.mul rate 107 outU11 outU11
def startU12 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 20066706910856162569131008 + x*(0 + x*(43983567941428652627409234 + x*(0 + x*(5391380255899314692702638 + x*(292236149401461463970740 + x*(46734788903552968163338 + x*(583672432542308047350 + x*(14335633368599220922 + x*(0 + x*(134240279823267))))))))))
  let v := 0 + x*(40244637536719336549452652 + x*(0 + x*(2365321815762090396703446 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(6826011965806551)))))))))
  S + 10937604254954 + (a - v) / d
def outU12 := row startU12 149

def gU13 := grid Nat.mul rate 149 outU12 outU12
def startU13 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 42165839537334178444790168 + x*(0 + x*(102442074189418197068684776 + x*(1431559742832121923585107 + x*(13410841103568434365773287 + x*(860734919836113757553524 + x*(104207664881528291110576 + x*(1305013133371240772533 + x*(28499402198203416902 + x*(0 + x*(237091777414501))))))))))
  let v := 0 + x*(80099911328297420079110228 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(19963250036438957)))))))))
  S + 25762880031481 + (a - v) / d
def hullU13 : Hull :=
  (.fork 262 (.fork 201 (.fork 176 (.ray 18478613502223235766 1592687919545 37189301458427)
    (.ray 18479361257584533473 1457810314722 41172582919338))
    (.fork 230 (.ray 18480150438289015339 1334354890014 41481627877181)
    (.ray 18480984873462097015 1221354352156 33011770834281)))
    (.fork 341 (.fork 302 (.ray 18481853924235396796 1117923323618 30831938221342)
    (.ray 18482645464370086152 1034632361503 36877582542609))
    (.fork 386 (.ray 18483490813915595221 957546998844 27983980020862)
    (.ray 18484371472873282240 886204886984 25776287836889))))
def outU13 := row (curve 5 155 startU13 hullU13) 388

def gU14 := grid Nat.mul rate 388 outU6 outU13
def startU14 (_ : ℕ) := 18519500783928308861
def hullU14ll : Hull :=
  (.fork 6 (.fork 3 (.ray 18522205719570799764 16223177121399 593734687003885)
    (.ray 18524202152594844551 10774539033801 634724892073746))
    (.fork 10 (.ray 18527002013239819282 6922299136532 603987786859419)
    (.fork 16 (.ray 18530163008684341544 4700245785012 211866181617169)
    (.ray 18532857062854571084 3410460508330 143277018892846))))
def hullU14lr : Hull :=
  (.fork 56 (.fork 38 (.ray 18535652255436376025 2529955591717 152192297647786)
    (.ray 18538562992206989743 1918757931295 182436709022840))
    (.fork 80 (.ray 18541938950640352360 1455216056345 82971361303071)
    (.fork 102 (.ray 18544705475459716817 1179388851797 68834800366505)
    (.ray 18546597490691297203 1032791172945 81953398127689))))
def hullU14l := Hull.fork 25 hullU14ll hullU14lr
def hullU14rl : Hull :=
  (.fork 186 (.fork 155 (.ray 18548480646488020774 914474763796 102818258888020)
    (.ray 18550425172521779300 818718569835 53678622063321))
    (.fork 213 (.ray 18553005176097893723 709065625255 67337043805072)
    (.fork 251 (.ray 18555232644092283608 627835168577 46859544741676)
    (.ray 18557323964651702118 562093489794 55810511042308))))
def hullU14rr : Hull :=
  (.fork 485 (.fork 351 (.ray 18559562680900676170 503235733010 56653017056310)
    (.fork 409 (.ray 18561707501769021866 455552144742 40334993474494)
    (.ray 18564205264685780402 407850511785 34269438928284)))
    (.fork 562 (.ray 18566592148478790558 369205052802 36592962052187)
    (.fork 683 (.ray 18568820671468037023 337938730882 38564279235475)
    (.ray 18573348223889106261 286274287686 27018941038864))))
def hullU14r := Hull.fork 299 hullU14rl hullU14rr
def hullU14 := Hull.fork 126 hullU14l hullU14r
def outU14 := row (curve 7 1 startU14 hullU14) 837

def gU15 := grid Nat.mul rate 837 outU7 outU14
def startU15 (_ : ℕ) := 18657751161499811181
def hullU15ll : Hull :=
  (.fork 11 (.fork 4 (.ray 18664025019515429559 13577896475409 850389269274959)
    (.fork 7 (.ray 18668690605579598081 8723367259869 805571585681166)
    (.ray 18673155126437064483 5989051826244 1015179689565325)))
    (.fork 17 (.ray 18678682012304756713 4203774412269 508831785347227)
    (.fork 26 (.ray 18683580040627773758 3118453521059 295564305116852)
    (.ray 18689399630378784275 2237834801276 182403329140058))))
def hullU15lrl : Hull :=
  (.fork 61 (.ray 18695335802692845072 1660075715581 222783361875301)
    (.fork 88 (.ray 18701110320444291145 1287189840378 233759623031036)
    (.ray 18707708879796642069 998061515882 97923528971218)))
def hullU15lrr : Hull :=
  (.fork 222 (.fork 171 (.ray 18714872998880386742 773877137806 85830832358139)
    (.ray 18721812364186927717 613471145078 113337366320373))
    (.fork 262 (.ray 18726105985000797052 537216866623 107451878588295)
    (.ray 18729895910804959653 480963982984 62623216103740)))
def hullU15lr := Hull.fork 125 hullU15lrl hullU15lrr
def hullU15l := Hull.fork 41 hullU15ll hullU15lr
def hullU15rl : Hull :=
  (.fork 508 (.fork 366 (.ray 18734293638131179566 425864817840 60154680261774)
    (.fork 436 (.ray 18738467665729400498 381271794924 56505057027819)
    (.ray 18742903858454991168 341348182604 56698933735909)))
    (.fork 595 (.ray 18747084678589756246 309004083949 66313421210822)
    (.fork 689 (.ray 18752022424038072571 276647745460 50674753213703)
    (.ray 18756129601125409603 253219687251 38890377708922))))
def hullU15rrl : Hull :=
  (.fork 928 (.ray 18761024167864661197 229226114227 45401318286303)
    (.fork 1074 (.ray 18766174525346520324 207506027727 51940827069702)
    (.ray 18770995068989452664 189933271845 31833701574605)))
def hullU15rrr : Hull :=
  (.fork 1630 (.fork 1422 (.ray 18776042863792029382 173848673935 31221155925308)
    (.ray 18781378699391498843 159126208564 36507044707730))
    (.fork 1931 (.ray 18786329947918749878 147270498312 30283801799019)
    (.ray 18796042690304506682 127546206736 30185513170979)))
def hullU15rr := Hull.fork 1232 hullU15rrl hullU15rrr
def hullU15r := Hull.fork 800 hullU15rl hullU15rr
def hullU15 := Hull.fork 313 hullU15l hullU15r
def outU15 := row (curve 8 1 startU15 hullU15) 2229

def gU16 := grid Nat.mul rate 2229 outU8 outU15
def startU16 (_ : ℕ) := 18984963743302373401
def hullU16llll : Hull :=
  (.fork 3 (.ray 18994765575612679685 15570346270282 1268910553922440)
    (.ray 19002988740099172186 9676956964792 1286516456246554))
def hullU16lllr : Hull :=
  (.fork 10 (.ray 19013247007206853314 6217137515720 1276287057818588)
    (.ray 19021877447197178770 4511104938350 1278410294306405))
def hullU16lll := Hull.fork 6 hullU16llll hullU16lllr
def hullU16llrl : Hull :=
  (.fork 23 (.ray 19031887744472612895 3273221432427 735973817635812)
    (.ray 19041542969348605261 2455155295715 522561214451891))
def hullU16llrr : Hull :=
  (.fork 50 (.ray 19052828150980680266 1781440920505 239022699145055)
    (.ray 19064566237482618101 1321512566158 220213677401511))
def hullU16llr := Hull.fork 32 hullU16llrl hullU16llrr
def hullU16ll := Hull.fork 15 hullU16lll hullU16llr
def hullU16lrll : Hull :=
  (.fork 97 (.ray 19073832599709444492 1047595009066 293076893112832)
    (.ray 19085908679196819503 803349298954 257095542046697))
def hullU16lrlr : Hull :=
  (.fork 191 (.ray 19098087233391000561 629829261983 118020250519432)
    (.ray 19111932594128105456 488357139128 105483973394173))
def hullU16lrl := Hull.fork 136 hullU16lrll hullU16lrlr
def hullU16lrrl : Hull :=
  (.fork 364 (.ray 19125090053039832055 391438350668 136058913342273)
    (.ray 19139603613681161653 313753951969 86600789046278))
def hullU16lrrrl : Hull :=
  (.ray 19153884440241388585 257112063298 60721217606447)
def hullU16lrrrr : Hull :=
  (.fork 836 (.ray 19169460401542193016 210695714518 72306513920968)
    (.ray 19180674098265585056 184506300700 64873837735893))
def hullU16lrrr := Hull.fork 656 hullU16lrrrl hullU16lrrrr
def hullU16lrr := Hull.fork 492 hullU16lrrl hullU16lrrr
def hullU16lr := Hull.fork 266 hullU16lrl hullU16lrr
def hullU16l := Hull.fork 67 hullU16ll hullU16lr
def hullU16rlll : Hull :=
  (.fork 1150 (.ray 19189468755406637043 167023594488 46912324590738)
    (.ray 19196792918857035245 154579488898 49367523932320))
def hullU16rllr : Hull :=
  (.fork 1509 (.ray 19207492413765458730 138393210056 48001953988880)
    (.ray 19215445264879580148 128082213432 58147837773684))
def hullU16rll := Hull.fork 1291 hullU16rlll hullU16rllr
def hullU16rlrl : Hull :=
  (.fork 1951 (.ray 19226130313812019156 115945914021 38034375591446)
    (.ray 19233568184042432907 108500864401 34192510206451))
def hullU16rlrr : Hull :=
  (.fork 2550 (.ray 19246492624834319150 97139556000 35889866679961)
    (.ray 19254623782676632898 90902088983 46088690253798))
def hullU16rlr := Hull.fork 2223 hullU16rlrl hullU16rlrr
def hullU16rl := Hull.fork 1717 hullU16rll hullU16rlr
def hullU16rrll : Hull :=
  (.fork 3304 (.ray 19267494143169025308 82288754318 30758878465447)
    (.ray 19276434836947009538 77004878088 27439587343523))
def hullU16rrlr : Hull :=
  (.fork 4074 (.ray 19285943827888394506 72060286955 33383585830355)
    (.ray 19297142470047132856 66691429804 32897194637432))
def hullU16rrl := Hull.fork 3759 hullU16rrll hullU16rrlr
def hullU16rrrl : Hull :=
  (.fork 5107 (.ray 19305614505766777941 63103215003 24395620665991)
    (.ray 19317908232067671224 58401705177 23001839737481))
def hullU16rrrrl : Hull :=
  (.ray 19326999183951076776 55259504395 28425751172565)
def hullU16rrrrr : Hull :=
  (.fork 7345 (.ray 19336636700090006249 52286364186 22590361307588)
    (.ray 19362970955347791241 45283525841 22196814029586))
def hullU16rrrr := Hull.fork 6328 hullU16rrrrl hullU16rrrrr
def hullU16rrr := Hull.fork 5655 hullU16rrrl hullU16rrrr
def hullU16rr := Hull.fork 4607 hullU16rrl hullU16rrr
def hullU16r := Hull.fork 2915 hullU16rl hullU16rr
def hullU16 := Hull.fork 981 hullU16l hullU16r
def outU16 := row (curve 9 1 startU16 hullU16) 8758
def faceU16 := curve 9 1 startU16 hullU16

def shapeU0 := Shp.tip 3
def shapeU1 := Shp.join 0 9 shapeU0 shapeU0
def shapeU2 := Shp.join 0 66 shapeU1 shapeU1
def shapeU3 := Shp.join 4 73 shapeU2 shapeU2
def shapeU4 := Shp.join 4 107 shapeU3 shapeU3
def shapeU5 := Shp.join 5 149 shapeU4 shapeU4
def shapeU6 := Shp.join 5 388 shapeU5 shapeU5
def shapeU7 := Shp.join 7 837 shapeU6 shapeU6
def shapeU8 := Shp.join 8 2229 shapeU7 shapeU7
def shapeU9 := Shp.join 9 8758 shapeU8 shapeU8
def shapeU10 := Shp.join 0 73 shapeU1 shapeU1
def shapeU11 := Shp.join 4 107 shapeU10 shapeU10
def shapeU12 := Shp.join 5 149 shapeU11 shapeU11
def shapeU13 := Shp.join 5 388 shapeU12 shapeU12
def shapeU14 := Shp.join 7 837 shapeU6 shapeU13
def shapeU15 := Shp.join 8 2229 shapeU7 shapeU14
def shapeU16 := Shp.join 9 8758 shapeU8 shapeU15

theorem shape1 : tr 1 = .join 6 (mT 1) shapeU9 shapeU16 := by rfl
theorem hullU4_ok : hullU4.valid 4 gU4 = true := by decide +kernel
theorem cdfU4_1 : segment (cdf 4 gU4) startU4 40 1 = true := by decide +kernel
theorem cdfU4_41 : segment (cdf 4 gU4) startU4 40 41 = true := by decide +kernel

theorem cdfU5_1 : segment (cdf 5 gU5) startU5 40 1 = true := by decide +kernel
theorem cdfU5_41 : segment (cdf 5 gU5) startU5 40 41 = true := by decide +kernel
theorem cdfU5_81 : segment (cdf 5 gU5) startU5 40 81 = true := by decide +kernel
theorem cdfU5_121 : segment (cdf 5 gU5) startU5 29 121 = true := by decide +kernel

theorem hullU6_ok : hullU6.valid 5 gU6 = true := by decide +kernel
theorem cdfU6_1 : segment (cdf 5 gU6) startU6 40 1 = true := by decide +kernel
theorem cdfU6_41 : segment (cdf 5 gU6) startU6 40 41 = true := by decide +kernel
theorem cdfU6_81 : segment (cdf 5 gU6) startU6 40 81 = true := by decide +kernel
theorem cdfU6_121 : segment (cdf 5 gU6) startU6 35 121 = true := by decide +kernel

theorem hullU7ll_ok : hullU7ll.valid 7 gU7 = true := by decide +kernel
theorem hullU7lr_ok : hullU7lr.valid 7 gU7 = true := by decide +kernel
theorem hullU7l_ok : hullU7l.valid 7 gU7 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU7ll_ok, hullU7lr_ok⟩
theorem hullU7rl_ok : hullU7rl.valid 7 gU7 = true := by decide +kernel
theorem hullU7rr_ok : hullU7rr.valid 7 gU7 = true := by decide +kernel
theorem hullU7r_ok : hullU7r.valid 7 gU7 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU7rl_ok, hullU7rr_ok⟩
theorem hullU7_ok : hullU7.valid 7 gU7 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU7l_ok, hullU7r_ok⟩
theorem cdfU7_1 : segment (cdf 7 gU7) startU7 1 1 = true := by decide +kernel

theorem hullU8ll_ok : hullU8ll.valid 8 gU8 = true := by decide +kernel
theorem hullU8lrl_ok : hullU8lrl.valid 8 gU8 = true := by decide +kernel
theorem hullU8lrr_ok : hullU8lrr.valid 8 gU8 = true := by decide +kernel
theorem hullU8lr_ok : hullU8lr.valid 8 gU8 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU8lrl_ok, hullU8lrr_ok⟩
theorem hullU8l_ok : hullU8l.valid 8 gU8 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU8ll_ok, hullU8lr_ok⟩
theorem hullU8rl_ok : hullU8rl.valid 8 gU8 = true := by decide +kernel
theorem hullU8rrl_ok : hullU8rrl.valid 8 gU8 = true := by decide +kernel
theorem hullU8rrr_ok : hullU8rrr.valid 8 gU8 = true := by decide +kernel
theorem hullU8rr_ok : hullU8rr.valid 8 gU8 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU8rrl_ok, hullU8rrr_ok⟩
theorem hullU8r_ok : hullU8r.valid 8 gU8 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU8rl_ok, hullU8rr_ok⟩
theorem hullU8_ok : hullU8.valid 8 gU8 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU8l_ok, hullU8r_ok⟩
theorem cdfU8_1 : segment (cdf 8 gU8) startU8 1 1 = true := by decide +kernel

theorem hullU9llll_ok : hullU9llll.valid 9 gU9 = true := by decide +kernel
theorem hullU9lllr_ok : hullU9lllr.valid 9 gU9 = true := by decide +kernel
theorem hullU9lll_ok : hullU9lll.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9llll_ok, hullU9lllr_ok⟩
theorem hullU9llrl_ok : hullU9llrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9llrr_ok : hullU9llrr.valid 9 gU9 = true := by decide +kernel
theorem hullU9llr_ok : hullU9llr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9llrl_ok, hullU9llrr_ok⟩
theorem hullU9ll_ok : hullU9ll.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9lll_ok, hullU9llr_ok⟩
theorem hullU9lrll_ok : hullU9lrll.valid 9 gU9 = true := by decide +kernel
theorem hullU9lrlr_ok : hullU9lrlr.valid 9 gU9 = true := by decide +kernel
theorem hullU9lrl_ok : hullU9lrl.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9lrll_ok, hullU9lrlr_ok⟩
theorem hullU9lrrl_ok : hullU9lrrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9lrrrl_ok : hullU9lrrrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9lrrrr_ok : hullU9lrrrr.valid 9 gU9 = true := by decide +kernel
theorem hullU9lrrr_ok : hullU9lrrr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9lrrrl_ok, hullU9lrrrr_ok⟩
theorem hullU9lrr_ok : hullU9lrr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9lrrl_ok, hullU9lrrr_ok⟩
theorem hullU9lr_ok : hullU9lr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9lrl_ok, hullU9lrr_ok⟩
theorem hullU9l_ok : hullU9l.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9ll_ok, hullU9lr_ok⟩
theorem hullU9rlll_ok : hullU9rlll.valid 9 gU9 = true := by decide +kernel
theorem hullU9rllr_ok : hullU9rllr.valid 9 gU9 = true := by decide +kernel
theorem hullU9rll_ok : hullU9rll.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rlll_ok, hullU9rllr_ok⟩
theorem hullU9rlrl_ok : hullU9rlrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9rlrr_ok : hullU9rlrr.valid 9 gU9 = true := by decide +kernel
theorem hullU9rlr_ok : hullU9rlr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rlrl_ok, hullU9rlrr_ok⟩
theorem hullU9rl_ok : hullU9rl.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rll_ok, hullU9rlr_ok⟩
theorem hullU9rrll_ok : hullU9rrll.valid 9 gU9 = true := by decide +kernel
theorem hullU9rrlr_ok : hullU9rrlr.valid 9 gU9 = true := by decide +kernel
theorem hullU9rrl_ok : hullU9rrl.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rrll_ok, hullU9rrlr_ok⟩
theorem hullU9rrrl_ok : hullU9rrrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9rrrrl_ok : hullU9rrrrl.valid 9 gU9 = true := by decide +kernel
theorem hullU9rrrrr_ok : hullU9rrrrr.valid 9 gU9 = true := by decide +kernel
theorem hullU9rrrr_ok : hullU9rrrr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rrrrl_ok, hullU9rrrrr_ok⟩
theorem hullU9rrr_ok : hullU9rrr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rrrl_ok, hullU9rrrr_ok⟩
theorem hullU9rr_ok : hullU9rr.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rrl_ok, hullU9rrr_ok⟩
theorem hullU9r_ok : hullU9r.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9rl_ok, hullU9rr_ok⟩
theorem hullU9_ok : hullU9.valid 9 gU9 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU9l_ok, hullU9r_ok⟩
theorem cdfU9_1 : segment (cdf 9 gU9) startU9 1 1 = true := by decide +kernel
theorem monoU9_1 : segment faceU9 (later faceU9) 3000 1 = true := by decide +kernel
theorem monoU9_3001 : segment faceU9 (later faceU9) 3000 3001 = true := by decide +kernel
theorem monoU9_6001 : segment faceU9 (later faceU9) 2757 6001 = true := by decide +kernel

theorem hullU11_ok : hullU11.valid 4 gU11 = true := by decide +kernel
theorem cdfU11_1 : segment (cdf 4 gU11) startU11 40 1 = true := by decide +kernel
theorem cdfU11_41 : segment (cdf 4 gU11) startU11 40 41 = true := by decide +kernel

theorem cdfU12_1 : segment (cdf 5 gU12) startU12 40 1 = true := by decide +kernel
theorem cdfU12_41 : segment (cdf 5 gU12) startU12 40 41 = true := by decide +kernel
theorem cdfU12_81 : segment (cdf 5 gU12) startU12 40 81 = true := by decide +kernel
theorem cdfU12_121 : segment (cdf 5 gU12) startU12 29 121 = true := by decide +kernel

theorem hullU13_ok : hullU13.valid 5 gU13 = true := by decide +kernel
theorem cdfU13_1 : segment (cdf 5 gU13) startU13 40 1 = true := by decide +kernel
theorem cdfU13_41 : segment (cdf 5 gU13) startU13 40 41 = true := by decide +kernel
theorem cdfU13_81 : segment (cdf 5 gU13) startU13 40 81 = true := by decide +kernel
theorem cdfU13_121 : segment (cdf 5 gU13) startU13 35 121 = true := by decide +kernel

theorem hullU14ll_ok : hullU14ll.valid 7 gU14 = true := by decide +kernel
theorem hullU14lr_ok : hullU14lr.valid 7 gU14 = true := by decide +kernel
theorem hullU14l_ok : hullU14l.valid 7 gU14 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU14ll_ok, hullU14lr_ok⟩
theorem hullU14rl_ok : hullU14rl.valid 7 gU14 = true := by decide +kernel
theorem hullU14rr_ok : hullU14rr.valid 7 gU14 = true := by decide +kernel
theorem hullU14r_ok : hullU14r.valid 7 gU14 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU14rl_ok, hullU14rr_ok⟩
theorem hullU14_ok : hullU14.valid 7 gU14 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU14l_ok, hullU14r_ok⟩
theorem cdfU14_1 : segment (cdf 7 gU14) startU14 1 1 = true := by decide +kernel

theorem hullU15ll_ok : hullU15ll.valid 8 gU15 = true := by decide +kernel
theorem hullU15lrl_ok : hullU15lrl.valid 8 gU15 = true := by decide +kernel
theorem hullU15lrr_ok : hullU15lrr.valid 8 gU15 = true := by decide +kernel
theorem hullU15lr_ok : hullU15lr.valid 8 gU15 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU15lrl_ok, hullU15lrr_ok⟩
theorem hullU15l_ok : hullU15l.valid 8 gU15 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU15ll_ok, hullU15lr_ok⟩
theorem hullU15rl_ok : hullU15rl.valid 8 gU15 = true := by decide +kernel
theorem hullU15rrl_ok : hullU15rrl.valid 8 gU15 = true := by decide +kernel
theorem hullU15rrr_ok : hullU15rrr.valid 8 gU15 = true := by decide +kernel
theorem hullU15rr_ok : hullU15rr.valid 8 gU15 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU15rrl_ok, hullU15rrr_ok⟩
theorem hullU15r_ok : hullU15r.valid 8 gU15 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU15rl_ok, hullU15rr_ok⟩
theorem hullU15_ok : hullU15.valid 8 gU15 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU15l_ok, hullU15r_ok⟩
theorem cdfU15_1 : segment (cdf 8 gU15) startU15 1 1 = true := by decide +kernel

theorem hullU16llll_ok : hullU16llll.valid 9 gU16 = true := by decide +kernel
theorem hullU16lllr_ok : hullU16lllr.valid 9 gU16 = true := by decide +kernel
theorem hullU16lll_ok : hullU16lll.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16llll_ok, hullU16lllr_ok⟩
theorem hullU16llrl_ok : hullU16llrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16llrr_ok : hullU16llrr.valid 9 gU16 = true := by decide +kernel
theorem hullU16llr_ok : hullU16llr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16llrl_ok, hullU16llrr_ok⟩
theorem hullU16ll_ok : hullU16ll.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16lll_ok, hullU16llr_ok⟩
theorem hullU16lrll_ok : hullU16lrll.valid 9 gU16 = true := by decide +kernel
theorem hullU16lrlr_ok : hullU16lrlr.valid 9 gU16 = true := by decide +kernel
theorem hullU16lrl_ok : hullU16lrl.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16lrll_ok, hullU16lrlr_ok⟩
theorem hullU16lrrl_ok : hullU16lrrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16lrrrl_ok : hullU16lrrrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16lrrrr_ok : hullU16lrrrr.valid 9 gU16 = true := by decide +kernel
theorem hullU16lrrr_ok : hullU16lrrr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16lrrrl_ok, hullU16lrrrr_ok⟩
theorem hullU16lrr_ok : hullU16lrr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16lrrl_ok, hullU16lrrr_ok⟩
theorem hullU16lr_ok : hullU16lr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16lrl_ok, hullU16lrr_ok⟩
theorem hullU16l_ok : hullU16l.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16ll_ok, hullU16lr_ok⟩
theorem hullU16rlll_ok : hullU16rlll.valid 9 gU16 = true := by decide +kernel
theorem hullU16rllr_ok : hullU16rllr.valid 9 gU16 = true := by decide +kernel
theorem hullU16rll_ok : hullU16rll.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rlll_ok, hullU16rllr_ok⟩
theorem hullU16rlrl_ok : hullU16rlrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16rlrr_ok : hullU16rlrr.valid 9 gU16 = true := by decide +kernel
theorem hullU16rlr_ok : hullU16rlr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rlrl_ok, hullU16rlrr_ok⟩
theorem hullU16rl_ok : hullU16rl.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rll_ok, hullU16rlr_ok⟩
theorem hullU16rrll_ok : hullU16rrll.valid 9 gU16 = true := by decide +kernel
theorem hullU16rrlr_ok : hullU16rrlr.valid 9 gU16 = true := by decide +kernel
theorem hullU16rrl_ok : hullU16rrl.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rrll_ok, hullU16rrlr_ok⟩
theorem hullU16rrrl_ok : hullU16rrrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16rrrrl_ok : hullU16rrrrl.valid 9 gU16 = true := by decide +kernel
theorem hullU16rrrrr_ok : hullU16rrrrr.valid 9 gU16 = true := by decide +kernel
theorem hullU16rrrr_ok : hullU16rrrr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rrrrl_ok, hullU16rrrrr_ok⟩
theorem hullU16rrr_ok : hullU16rrr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rrrl_ok, hullU16rrrr_ok⟩
theorem hullU16rr_ok : hullU16rr.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rrl_ok, hullU16rrr_ok⟩
theorem hullU16r_ok : hullU16r.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16rl_ok, hullU16rr_ok⟩
theorem hullU16_ok : hullU16.valid 9 gU16 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullU16l_ok, hullU16r_ok⟩
theorem cdfU16_1 : segment (cdf 9 gU16) startU16 1 1 = true := by decide +kernel
theorem monoU16_1 : segment faceU16 (later faceU16) 3000 1 = true := by decide +kernel
theorem monoU16_3001 : segment faceU16 (later faceU16) 3000 3001 = true := by decide +kernel
theorem monoU16_6001 : segment faceU16 (later faceU16) 2757 6001 = true := by decide +kernel

theorem rootHT1 : sparseTest rate (2*8758) faceU9 faceU16 rootStep
    (tilt (params 1)) 1146 (params 1).R0 = true := by decide +kernel

theorem by_cdf {C n zn b : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {f : ℕ → ℕ} (init : ∀ i, 1 ≤ i → i ≤ n → cdf b (grid Nat.mul zn C A B) i ≤ f i) :
    Bounds b C n z A B (row f n) := by
  refine of_bound a d ?_
  intro T ht hn
  exact (cdf_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd) ht).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (init T ht hn)) S_pos.le)

theorem majorU9 : Major 8758 outU9 faceU9 := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 3001
  · exact segment_ok monoU9_1 i hi a
  by_cases b : i < 6001
  · exact segment_ok monoU9_3001 i (by omega) b
  · exact segment_ok monoU9_6001 i (by omega) he

theorem majorU16 : Major 8758 outU16 faceU16 := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 3001
  · exact segment_ok monoU16_1 i hi a
  by_cases b : i < 6001
  · exact segment_ok monoU16_3001 i (by omega) b
  · exact segment_ok monoU16_6001 i (by omega) he

theorem halves1 {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S) (hu : z * S ≤ rate)
    (bal : BalAt π res (.join 6 (mT 1) shapeU9 shapeU16)) :
    Tb outU9 ∧ Tb outU16 ∧ Bd π res z shapeU9 outU9 ∧ Bd π res z shapeU16 outU16 ∧
      RootPay (params 1) z outU9 outU16 := by
  have bal9 := bal.2.1
  have bal16 := bal.2.2
  have bal8 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal5 := bal6.2.1
  have bal4 := bal5.2.1
  have bal3 := bal4.2.1
  have bal2 := bal3.2.1
  have bal1 := bal2.2.1
  have bal15 := bal16.2.2
  have bal14 := bal15.2.2
  have bal13 := bal14.2.2
  have bal12 := bal13.2.2
  have bal11 := bal12.2.2
  have bal10 := bal11.2.2

  have len : 3 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeU0 t0 := by
    intro j hj
    rw [shapeU0, ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 3 9 z t0 t0 outU1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 9 66 z outU1 outU1 outU2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 66 73 z outU2 outU2 outU3 := tail_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 73 107 z outU3 outU3 outU4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 hullU4_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU4_1 i (by omega) h1
    exact segment_ok cdfU4_41 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 107 149 z outU4 outU4 outU5 := by
    refine by_cdf hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU5_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU5_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU5_81 i (by omega) h81
    exact segment_ok cdfU5_121 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 149 388 z outU5 outU5 outU6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 hullU6_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU6_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU6_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU6_81 i (by omega) h81
    exact segment_ok cdfU6_121 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 388 837 z outU6 outU6 outU7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 hullU7_ok ?_
    intro i hi he
    exact segment_ok cdfU7_1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 837 2229 z outU7 outU7 outU8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 hullU8_ok ?_
    intro i hi he
    exact segment_ok cdfU8_1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 9 2229 8758 z outU8 outU8 outU9 := by
    refine curve_ok hz hu v8.1 v8.1 (by decide) v8.2.1 v8.2.1 hullU9_ok ?_
    intro i hi he
    exact segment_ok cdfU9_1 i (by omega) (by omega)
  have bd9 := v9.join hz v8.1 v8.1 v8.2.1 v8.2.1 rfl rfl bal9 bd8 bd8
  have v10 : Bounds 0 9 73 z outU1 outU1 outU10 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd10 := v10.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal10 bd1 bd1
  have v11 : Bounds 4 73 107 z outU10 outU10 outU11 := by
    refine curve_ok hz hu v10.1 v10.1 (by decide) v10.2.1 v10.2.1 hullU11_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU11_1 i (by omega) h1
    exact segment_ok cdfU11_41 i (by omega) (by omega)
  have bd11 := v11.join hz v10.1 v10.1 v10.2.1 v10.2.1 rfl rfl bal11 bd10 bd10
  have v12 : Bounds 5 107 149 z outU11 outU11 outU12 := by
    refine by_cdf hz hu v11.1 v11.1 (by decide) v11.2.1 v11.2.1 ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU12_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU12_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU12_81 i (by omega) h81
    exact segment_ok cdfU12_121 i (by omega) (by omega)
  have bd12 := v12.join hz v11.1 v11.1 v11.2.1 v11.2.1 rfl rfl bal12 bd11 bd11
  have v13 : Bounds 5 149 388 z outU12 outU12 outU13 := by
    refine curve_ok hz hu v12.1 v12.1 (by decide) v12.2.1 v12.2.1 hullU13_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU13_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU13_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU13_81 i (by omega) h81
    exact segment_ok cdfU13_121 i (by omega) (by omega)
  have bd13 := v13.join hz v12.1 v12.1 v12.2.1 v12.2.1 rfl rfl bal13 bd12 bd12
  have v14 : Bounds 7 388 837 z outU6 outU13 outU14 := by
    refine curve_ok hz hu v6.1 v13.1 (by decide) v6.2.1 v13.2.1 hullU14_ok ?_
    intro i hi he
    exact segment_ok cdfU14_1 i (by omega) (by omega)
  have bd14 := v14.join hz v6.1 v13.1 v6.2.1 v13.2.1 rfl rfl bal14 bd6 bd13
  have v15 : Bounds 8 837 2229 z outU7 outU14 outU15 := by
    refine curve_ok hz hu v7.1 v14.1 (by decide) v7.2.1 v14.2.1 hullU15_ok ?_
    intro i hi he
    exact segment_ok cdfU15_1 i (by omega) (by omega)
  have bd15 := v15.join hz v7.1 v14.1 v7.2.1 v14.2.1 rfl rfl bal15 bd7 bd14
  have v16 : Bounds 9 2229 8758 z outU8 outU15 outU16 := by
    refine curve_ok hz hu v8.1 v15.1 (by decide) v8.2.1 v15.2.1 hullU16_ok ?_
    intro i hi he
    exact segment_ok cdfU16_1 i (by omega) (by omega)
  have bd16 := v16.join hz v8.1 v15.1 v8.2.1 v15.2.1 rfl rfl bal16 bd8 bd15

  exact ⟨v9.1,v16.1,bd9,bd16,
    sparse_pay (params_ok 1 (by decide)).1 hz lo hu majorU9 majorU16
      (by decide) (by decide) v9.1.1 v16.1.1 v9.2.1 v16.2.1 rootHT1⟩
end
end Fraction

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.BudU ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (Shp errF errG BalAt Mo MoU MoU_eq geo)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le)
open scoped BigOperators ENNReal

theorem zr_zR' : zr = zR 3744996 := by rw [zr, zR]; norm_num
theorem zr_lo : ((18446798701602677371 : ℕ) : ℝ) ≤ zr * S := zr_zR' ▸ zS_rate.2

theorem rare_guard {i : ℕ} (hi : i ∈ [0,1,2,4,5,6]) :
    (errG (1/2^126) (tr i) + 1/2^86) * zr ^ hc60 i ≤ M / S := by
  have b : errF (1/2^126) (tr i) ≤ 1/2^41 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [err0, err1.trans (by norm_num), err2.trans (by norm_num), err4.trans (by norm_num),
      err5.trans (by norm_num), err6.trans (by norm_num)]
  have h7 : i < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  have hs : (Signer.sqs (tr i) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast sq60 i h7
  have g := (errG_le (by positivity : (0:ℝ) ≤ 1/2^126) (tr i)).trans
    (add_le_add b (mul_le_mul_of_nonneg_right hs (by positivity)))
  have cap := (pow_le_pow_right₀ zr_one (pays i hi).2.1).trans zr_times
  exact (mul_le_mul (add_le_add_left g (1/2^86)) cap (pow_nonneg (zero_le_one.trans zr_one) _) (by positivity)).trans (by norm_num [M,S])

theorem rare {i : ℕ} (hi : i ∈ [0,1,2,4,5,6]) :
    errG (1/2^126) (tr i) * zr ^ hc60 i ≤ M / S :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/2^86))
    (pow_nonneg (zero_le_one.trans zr_one) _)).trans (rare_guard hi)

theorem charge_le {i : Nat} (hi : i ∈ [0,1,2,4,5,6]) :
    ENNReal.ofReal ((limit i : ℝ) / S + (M : ℝ) / S) ≤ zSign ^ count i * qE (Sr (lay i)) := by
  obtain ⟨hx,_,hn⟩ := pays i hi
  have z0 := zero_le_one.trans zr_one
  have hn : (((limit i : ℝ) + M) * 10^10 ≤ SrN (lay i) * (pwL 18446798701602677371 16 (count i) : ℕ)) := by exact_mod_cast hn
  have g := hn.trans (mul_le_mul_of_nonneg_left (pwL_le z0 zr_lo 16 _ hx) (Nat.cast_nonneg _))
  rw [zr_eq, ← ENNReal.ofReal_pow z0, qE, Match2769.Sr, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_div, div_le_iff₀ S_pos, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- An offer replaces only the root query. Its address cannot coincide with a child. -/
theorem up_inj {l : Nat} (hl : l < 3) (p : HTPos) (ends : List (List Node)) :
    AskInjAt (upOf p l ends) (htShape l) (htHeight l) 0 := by
  obtain ⟨inj, fits⟩ := ask_ht l _ (by omega) (tree_lt l p) ends
  have root : ∀ i n, At (htShape l) (htHeight l) 0 (htHeight l) i n → i = 0 ∧ n = 0 := by
    intro i n atn
    have e := (At.anc fits atn).2
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at e
    have hh : 1 < htHeight l := by unfold htHeight; split <;> decide
    exact ⟨e, (okb_sound (ok_ht l (by omega)).1).2.2.2 _ _ _ _ atn |>.2.2 hh⟩
  have tags (k i n a b) := tag_TQ (by omega : l < 4) (tq_ask (by omega) (tree_lt l p) ends k i n a b)
  intro j j' i i' n n' a a' b b' t t' e
  simp only [upOf, upCtx] at e
  split_ifs at e with h h'
  · subst j j'
    have h1 := root _ _ t
    have h2 := root _ _ t'
    have h3 := wireHWots_inj (by omega : l+1 < 16) (by omega) (tree_lt (l+1) p) (tree_lt (l+1) p)
      (leafAt_lt' p (by omega)) (leafAt_lt' p (by omega)) (by decide) (by decide) e
    exact ⟨rfl,h1.1.trans h2.1.symm,h1.2.trans h2.2.symm,fun _ => h3.2.2.2.2⟩
  · have := tags j' i' n' a' b'; rw [← e,queryTag_wireHWots] at this; contradiction
  · have := tags j i n a b; rw [e,queryTag_wireHWots] at this; contradiction
  · exact inj _ _ _ _ _ _ _ _ _ _ t t' e

/-- The numerical checks depend on the shape and the acceptance
mass alone. In particular the carry and the absorber values are absent. -/
def HTList (l : Nat) : Prop :=
  geo (BudU.hit (l+1)) (tr l).cap (fun m => zr ^ m * Mo merkleNodeOf rsd zr (tr l) m) ≤ (limit l : ℝ) / S

def TopList (budget price : Nat) : Prop :=
  Mo merkleNodeOf rsd (zR budget) (tr 3) 1 ≤ (price : ℝ) / S

section
open ShrincsGolfCandidate.Match.Cost (Mon Bd rtU Tt)
open ShrincsGolfCandidate.Match (RootPay geo_pay pay_rt)

/-- Discharge a lower tree from the two half-list witnesses. The tilted
parameters, carry-zero acceptance count and moment limit are fixed by i. -/
theorem ht_paid {i : Nat} (hi : i < 3) {n : Nat} {l r : Shp}
    (shape : tr i = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap i 1)
    {A D : List Nat} (a : Mon A) (d : Mon D)
    (ba : Bd merkleNodeOf rsd zr l A) (bd : Bd merkleNodeOf rsd zr r D)
    (check : RootPay (params i) zr A D) :
    HTList i := by
  have hcr : 0 < htCarryT (i+1) := by unfold htCarryT; split <;> decide
  have hm := mean_acc (by omega : i+1 < 4) hcr
  have hx : (𝔼 v : BitVec 256, if accU (skipOK (i+1)) (i+1) 0 v then (1:ℝ) else 0) =
      ((params i).B : ℝ) / Tt := by
    rw [hm]
    change (↑(BudU.hit (i+1)) : ℝ) = (↑(K_HIT_144 * N_SKIP (lay i)) : ℝ) / Tt
    rw [(row60.1 i hi).2.1, BudU.hit, Tt]
    push_cast
    norm_num
  have hc' : l.cap ≤ (params i).C := by
    change l.cap ≤ mCap (min i 4) 1
    rwa [min_eq_left (by omega)]
  unfold HTList
  rw [← MoU_eq _ _ _ hm,shape,MoU_eq _ _ _ hx]
  have z0 := zero_le_one.trans zr_one
  refine geo_pay check zr_one hc' a d (fun T => expect_nonneg fun o _ => by split_ifs <;> positivity) ?_
  intro la ld T
  exact ShrincsGolfCandidate.Match.Cost.join_rhs zr_one a d la ld 6 n T l r
    (bal_rsd (by decide)) hc le_rfl ba bd

theorem ht_checked {i : Nat} (hi : i < 3) {n : Nat} {l r : Shp}
    (shape : tr i = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap i 1)
    {A D : List Nat} (a : Mon A) (d : Mon D)
    (ba : Bd merkleNodeOf rsd zr l A) (bd : Bd merkleNodeOf rsd zr r D)
    (check : rtU 18446798701602677371 18446798701602677395 (params i) A D = true) :
    HTList i := by
  have hu : zr * S ≤ (18446798701602677395 : ℕ) := by rw [zr_zR']; exact zS_rate.1
  exact ht_paid hi shape hc hC a d ba bd (pay_rt check zr_one zr_lo hu a d)

/-- Attach the upper joins to the eight-nonce lower tree. -/
theorem ht0_of_upper {A B C D : List ℕ}
    (p : Fraction.Bounds 5 147 385 zr Fraction.first5 Fraction.first5 A)
    (q : Fraction.Bounds 7 385 833 zr A A B)
    (r : Fraction.Bounds 8 833 2222 zr B B C)
    (u : Fraction.Bounds 9 2222 8735 zr C C D)
    (check : RootPay (params 0) zr D D) :
    HTList 0 := by
  have bal : BalAt merkleNodeOf rsd (tr 0) := (okb_sound (ok_ht 0 (by decide)).1).2.2.1.bal
  rw [Fraction.shape0] at bal
  have b9 := bal.2.1
  have b8 := b9.2.1
  have b7 := b8.2.1
  have b5 := b7.2.1
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,la,ba⟩ := Fraction.first5_bd zr_one hu b5.2.1
  have bp := p.join zr_one ta ta la la rfl rfl b5 ba ba
  have bq := q.join zr_one p.1 p.1 p.2.1 p.2.1 rfl rfl b7 bp bp
  have br := r.join zr_one q.1 q.1 q.2.1 q.2.1 rfl rfl b8 bq bq
  have bu := u.join zr_one r.1 r.1 r.2.1 r.2.1 rfl rfl b9 br br
  exact ht_paid (by decide : 0 < 3) Fraction.shape0 rfl (by decide) u.1.1 u.1.1 bu bu check

/-- The HT 0 list bound including the tilted offer loop. -/
theorem ht0 : HTList 0 := by
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨p,q,r,u,h⟩ := Fraction.upper0 zr_one zr_lo hu
  exact ht0_of_upper p q r u h

/-- The HT 2 list bound including the tilted offer loop. -/
theorem ht2 : HTList 2 := by
  have bal : BalAt merkleNodeOf rsd (tr 2) := (okb_sound (ok_ht 2 (by decide)).1).2.2.1.bal
  rw [Fraction.shape2] at bal
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,ba,h⟩ := Fraction.half2_bd zr_one zr_lo hu bal.2.1
  exact ht_paid (by decide : 2 < 3) Fraction.shape2 rfl (by decide) ta.1 ta.1 ba ba h

/-- The HT 1 list bound with the mixed-depth right half. -/
theorem ht1 : HTList 1 := by
  have bal : BalAt merkleNodeOf rsd (tr 1) := (okb_sound (ok_ht 1 (by decide)).1).2.2.1.bal
  rw [Fraction.shape1] at bal
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,td,ba,bd,h⟩ := Fraction.halves1 zr_one zr_lo hu bal
  exact ht_paid (by decide : 1 < 3) Fraction.shape1 rfl (by decide) ta.1 td.1 ba bd h

theorem ht_lists : ∀ l, l < 3 → HTList l := by
  intro l hl
  interval_cases l
  · exact ht0
  · exact ht1
  · exact ht2

/-- One successful root match suffices at both rates. -/
theorem top_sign : TopList 3744996 topLimit := by
  have bal : BalAt merkleNodeOf rsd (tr 3) := (okb_sound (ok_ht 3 (by decide)).1).2.2.1.bal
  unfold TopList
  rw [Fraction.shape3] at bal ⊢
  exact Fraction.signTop_bound (zR_one _) zS_rate.1 bal

theorem top_key : TopList 395263 keyLimit := by
  have bal : BalAt merkleNodeOf rsd (tr 3) := (okb_sound (ok_ht 3 (by decide)).1).2.2.1.bal
  unfold TopList
  rw [Fraction.shape3] at bal ⊢
  exact Fraction.keyTop_bound (zR_one _) zK_rate.1 bal
end

theorem top60 {S' : SearchFn} (hS : Like S') (num : TopList 3744996 topLimit) (ends : List (List Node)) :
    SearchCostS S' zSign (htCtx 3 0 ends) (htShape 3) (htHeight 3) (X 3) := by
  obtain ⟨inj,hf⟩ := ask_ht 3 0 (by decide) (by decide) ends
  obtain ⟨_,wf,bits,_⟩ := okb_sound (ok_ht 3 (by decide)).1
  obtain ⟨x,_,a,_,hh,hp⟩ := pays3
  rw [zr_eq,zr_zR']
  exact cost_of hS (fun _ _ _ => rfl) hp inj hf wf bits (one_ht' _ _ _) (zR_one _) (zR_pow (by decide))
    (hh.trans (by decide)) (sq60 3 (by decide)) (weak err3 (by decide)) num zS_rate.2 x a

theorem key60 {S' : SearchFn} (hS : Like S') (num : TopList 395263 keyLimit) : KeyTable60 S' := by
  intro ends
  obtain ⟨inj,hf⟩ := ask_ht 3 0 (by decide) (by decide) ends
  obtain ⟨_,wf,bits,_⟩ := okb_sound (ok_ht 3 (by decide)).1
  obtain ⟨_,x,_,a,hh,hp⟩ := pays3
  have hz : Match2769.zKey = ENNReal.ofReal (zR 395263) := by
    rw [Match2769.zKey, zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER, BUDGET_KEYGEN]
  rw [hz]
  exact cost_of hS (fun _ _ _ => rfl) hp inj hf wf bits (one_ht' _ _ _) (zR_one _) (zR_pow (by decide))
    hh (sq60 3 (by decide)) (weak err3 (by decide)) num zK_rate.2 x a

theorem joint60 {l : Nat} (hl : l < 3) (num : HTList l) (p : HTPos) (ends : List (List Node))
    {cr : Nat} (hcr : cr < htCarryT (l+1)) (ch : RCache) (fr : CapU.OfferFresh (upOf p l ends) ch)
    {α : Type} (P : OracleComp HashSpec α)
    (hg : ∀ h, Gd h (upOf p l ends) (htShape l) (htHeight l) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upOf p l ends) (JudgeAt (l+1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ hc60 l) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ zSign ^ count l * qE (Sr (l+1)) := by
  have hi : l ∈ [0,1,2,4,5,6] := by interval_cases l <;> decide
  obtain ⟨hf,hw,hb,_⟩ := okb_sound (ok_ht l (by omega)).1
  have hi' := up_inj hl p ends
  have hm : MoU merkleNodeOf rsd (JudgeAt (l+1) cr) zr (shp (htShape l)) ≤ (limit l : ℝ) / S := by
    rw [JudgeAt, MoU_eq _ _ _ (mean_acc (by omega) hcr)]
    have he : shp (htShape l) = tr l := by rw [tr,if_pos (by omega)]
    rw [he]; exact num
  have hr := rare hi
  rw [tr,if_pos (by omega)] at hr
  have hc := charge_le hi
  rw [(row60.1 l hl).2.1] at hc
  refine le_trans ?_ hc
  rw [zr_eq]
  have h1 := Bud.one_up (one_ht l (htTree l p.nat) ends) (htHeight l) (l+1) (htTree (l+1) p.nat) (p.leafAt (l+1))
  have plain : Signer.Plain (upOf p l ends) := fun _ _ _ => rfl
  obtain ⟨a,b,e⟩ := roots.1 l hl
  rw [e] at hf hw hb hi' hg hm hr
  exact (V_unsent_le _ plain _ P hi' hf hw hb (fun h g =>
    (hg h g).trans (searchU_lazy h _ plain h1 _ _ hw g)) hh (fresh_at fr.1 _ _) (fun _ => fr.1 ..) zr zr_one).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hm hr))


/-- A finite domain for all one-block messages. This is a type-level
sampling argument. No query table is computed or stored. -/
noncomputable def singles : Finset Query :=
  Finset.univ.image (fun a : Bytes 64 => (⟨0,a⟩ : Query))

theorem V_clear {α : Type} (P : OracleComp HashSpec α) (ch : RCache)
    (fresh : OnlyQueries (fun q => ch q = none) P) : ShrincsGolfCandidate.S2795.Budgets.V zSign P ch = ShrincsGolfCandidate.S2795.Budgets.V zSign P ∅ := by
  have clear : OnlyQueries (fun q => ch q = none) (countBlocks P) := by
    apply only_fst
    rw [countBlocks, fst_countWith]
    exact fresh
  let Q := footprint (countBlocks P)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q (Finset.Subset.refl _) ch (fun x => zSign ^ x.2),
      Signer.ev_run _ Q (Finset.Subset.refl _) ∅ (fun x => zSign ^ x.2)]
  refine congrArg (expectedValue _) (funext fun g => ?_)
  rw [evalWithAnswerFn_congr_of_onlyQueries clear
    (h1 := extend Q ch g) (h2 := extend Q ∅ g) (fun q hq => by simp [extend,hq])]

open Classical in
noncomputable def guardCharge (p : HTPos) (tops : List (Node × Node)) (ds : List Nat)
    (cr : Nat) (h : Hash) : Nat :=
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 2
  if Gd h c t k 0 then compBlocks h (fullU c (JudgeAt 0 cr) t k) else hc60 (4+p.sh)

/-- Required F comparison on a uniform oracle. Unlike HTList, the model
here does not assume that equal guards get independent answers. -/
def FList (s : Nat) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    expectedValue (tableDraw Q) (fun g => zSign ^ guardCharge p tops ds cr (extend Q ∅ g)) ≤
      ENNReal.ofReal ((limit (4+s) : ℝ) / S + (M : ℝ) / S)


section
open ShrincsGolfCandidate.Match (tries lst Goodn good_fail pr ex_prod ex_le_ex)
open ShrincsGolfCandidate.Match.Weighted (work offered offered_eq offered_rt Bound)
open ShrincsGolfCandidate.Match.Shp (Orc Inp)
open ShrincsGolfCandidate.Match.Cost (Mon rtU Tt)

/-- The numerical F check is independent of carry, position and guard
inputs. The charge at the offer itself is one. -/
def FPrice (s : ℕ) : Prop :=
  geo (BudU.hit 0) (tr (4+s)).cap (fun j => zr ^ j *
    ShrincsGolfCandidate.Match.Weighted.moment merkleNodeOf rsd ftsWeight zr (tr (4+s)) (4+s+2) j) ≤ (limit (4+s) : ℝ) / S

theorem f_checked {s n : ℕ} (hs : s < 3) {l r : Shp}
    (shape : tr (4+s) = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap 4 1)
    {A D : List ℕ} (a : Mon A) (d : Mon D)
    (ba : Bound merkleNodeOf rsd ftsWeight zr l (4+s+1) A)
    (bd : Bound merkleNodeOf rsd ftsWeight zr r (4+s+1) D)
    (check : rtU 18446798701602677371 18446798701602677395 (params (4+s)) A D = true) :
    FPrice s := by
  have hm := mean_acc (by decide : 0 < 4) (by decide : 0 < htCarryT 0)
  have hx : (𝔼 v : BitVec 256, if accU (skipOK 0) 0 0 v then (1:ℝ) else 0) =
      ((params (4+s)).B : ℝ) / Tt := by
    rw [hm]
    change (↑(BudU.hit 0) : ℝ) = (↑(K_HIT_144 * N_SKIP (lay (4+s))) : ℝ) / Tt
    rw [(row60.2 s hs).2.1, BudU.hit, Tt]
    push_cast
    norm_num
  have cap' : l.cap ≤ (params (4+s)).C := by
    change l.cap ≤ mCap (min (4+s) 4) 1
    rwa [min_eq_right (by omega)]
  have hu : zr * S ≤ (18446798701602677395 : ℕ) := by rw [zr_zR']; exact zS_rate.1
  unfold FPrice
  rw [← offered_eq _ _ _ _ hm,shape]
  exact offered_rt check zr_one zr_lo hu hx (bal_rsd (by change 6 ≤ 120; decide))
    hc cap' a d (by rw [show 4+s+1 = s+5 by omega]; rfl) ba bd

abbrev DrawF (s : ℕ) :=
  Orc Node Ans (tr (4+s)) × (Inp Node (tr (4+s)) → Ans)

def weightF (s cr : ℕ) (o : DrawF s) : ℕ :=
  let t := tr (4+s)
  let j := tries (JudgeAt 0 cr) o.2 (lst merkleNodeOf rsd t o.1)
  j + work merkleNodeOf rsd ftsWeight t (4+s+2) j o.1

/-- A coupling may use extra randomness. A collision of the intermediate
guard values is the only exceptional event needed here in addition to
short lists and twins, which are handled by good_fail. -/
def GuardCoupling (s : ℕ) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List ℕ), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    ∃ (Ω : Type) (_ : Fintype Ω) (real : Ω → Q → Ans) (model : Ω → DrawF s) (bad : Ω → Prop),
      (∀ f : (Q → Ans) → ℝ, (𝔼 i, f (real i)) = 𝔼 g, f g) ∧
      (∀ f : DrawF s → ℝ, (𝔼 i, f (model i)) = 𝔼 o, f o) ∧
      pr bad ≤ 1 / 2^86 ∧
      ∀ i, ¬bad i → Goodn merkleNodeOf rsd (tr (4+s)) (model i).1 →
        guardCharge p tops ds cr (extend Q ∅ (real i)) ≤ weightF s cr (model i)

theorem guard_cap (p : HTPos) (tops : List (Node × Node)) (ds : List ℕ)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) (cr : ℕ) (h : Hash) :
    guardCharge p tops ds cr h ≤ hc60 (4+p.sh) := by
  unfold guardCharge
  dsimp only
  split
  · have sh := sh_lt p
    have hc : Bud.One (upF p tops ds) := Bud.one_up (one_fts _ _ _) _ _ _ _
    refine (full_bound h _ ftsWeight hc (weigh_fts h p.nat tops ds hd) _ _ _).trans ?_
    unfold HTPos.uLog
    rw [(fts_caps _ sh).2, show 4+p.sh+2 = 6+p.sh by omega, Next60.hard_values.2.2 _ sh,
        (row60.2 _ sh).2.2]
  · exact le_rfl

open Classical in
theorem f_of_coupling {s : ℕ} (hs : s < 3) (price : FPrice s) (matchF : GuardCoupling s) :
    FList s := by
  intro p hps tops ds hd cr hcr Q hQ
  obtain ⟨Ω,inst,real,model,bad,hr,hm,hb,hgood⟩ := matchF p hps tops ds hd cr hcr Q hQ
  let t := tr (4+s)
  let C := hc60 (4+s)
  let G := fun o : DrawF s => Goodn merkleNodeOf rsd t o.1
  let paid := fun o : DrawF s =>
    (if G o then zr ^ weightF s cr o else 0) + (if ¬ G o then 1 else 0) * zr ^ C
  let actual := fun g : Q → Ans => guardCharge p tops ds cr (extend Q ∅ g)
  have z0 := zero_le_one.trans zr_one
  have point (i : Ω) : zr ^ actual (real i) ≤
      paid (model i) + (if bad i then 1 else 0) * zr ^ C := by
    have cap' : actual (real i) ≤ C := by
      unfold C; rw [← hps]; exact guard_cap p tops ds hd cr _
    by_cases b : bad i
    · simp only [paid, b, if_true, one_mul]
      exact (pow_le_pow_right₀ zr_one cap').trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    by_cases g : G (model i)
    · simpa only [paid, g, if_true, b, if_false, not_true, zero_mul, add_zero] using
        pow_le_pow_right₀ zr_one (hgood i b g)
    · simp only [paid, g, if_false, not_false_eq_true, if_true, one_mul, b, zero_mul,
        zero_add, add_zero]
      exact pow_le_pow_right₀ zr_one cap'
  have hnum : offered merkleNodeOf rsd ftsWeight (JudgeAt 0 cr) zr t (4+s+2) ≤
      (limit (4+s) : ℝ) / S := by
    rw [JudgeAt,offered_eq _ _ _ _ (mean_acc (by decide) hcr)]
    exact price
  have hf : pr (fun o : DrawF s => ¬ G o) ≤ errG (1/2^126) t := by
    obtain ⟨_,wf,bit,_⟩ := okb_sound (ok_fts (4+s) (by omega) (by omega)).1
    have e : t = shp (ftsShape (4+s)) := by unfold t tr; rw [if_neg (by omega)]
    refine le_trans (b := pr (fun o : Orc Node Ans t => ¬ Goodn merkleNodeOf rsd t o))
      (le_of_eq ?_) (good_fail _ _ _ share_merkle t (e ▸ wf.shp) (e ▸ bit.bal))
    rw [pr,ex_prod,pr]
    exact Finset.expect_congr rfl fun o _ => by
      by_cases good : Goodn merkleNodeOf rsd t o <;> simp [G, good]
  have hx := ex_le_ex (fun i => point i)
  rw [Finset.expect_add_distrib, hm paid, ← Finset.expect_mul, hr (fun g => zr ^ actual g)] at hx
  have hpaid : (𝔼 o, paid o) = offered merkleNodeOf rsd ftsWeight (JudgeAt 0 cr) zr t (4+s+2) +
      pr (fun o : DrawF s => ¬ G o) * zr ^ C := by
    unfold paid
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    rw [offered, pr]
    congr 1
    · apply congrArg (· * zr ^ C)
      exact Finset.expect_congr rfl fun o _ => by by_cases g : G o <;> simp [g]
  rw [hpaid, add_assoc, ← add_mul] at hx
  have hrare := rare_guard (i := 4+s) (by simp; omega)
  have total := hx.trans (add_le_add hnum ((mul_le_mul_of_nonneg_right
    (add_le_add hf hb) (pow_nonneg z0 C)).trans hrare))
  rw [zr_eq]
  simp_rw [← ENNReal.ofReal_pow z0]
  rw [ev_table Q (fun g => zr ^ actual g) (fun _ => pow_nonneg z0 _)]
  exact ENNReal.ofReal_le_ofReal total
end

theorem fts60 (p : HTPos) (num : FList p.sh) (tops : List (Node × Node)) (ds : List Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) {cr : Nat} (hcr : cr < htCarryT 0)
    (ch : RCache) (fr : ∀ q, site 0 p q → ch q = none)
    {α : Type} (P : OracleComp HashSpec α) (ho : OnlyQueries (site 0 p) P)
    (hg : ∀ h, Gd h (upF p tops ds) (ftsShape p.uLog) (p.uLog+2) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upF p tops ds) (JudgeAt 0 cr) (ftsShape p.uLog) (p.uLog+2)))
    (hh : ∀ h, compBlocks h P ≤ hc60 (4+p.sh)) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ zSign ^ count (4+p.sh) * qE (Sr 0) := by
  classical
  have sh := sh_lt p
  have hi : 4+p.sh ∈ [0,1,2,4,5,6] := by simp; omega
  have hc := charge_le hi
  rw [(row60.2 _ sh).2.1] at hc
  rw [V_clear P ch (onlyQueries_mono fr ho)]
  let Q := singles ∪ footprint (countBlocks P)
  refine le_trans ?_ ((num p rfl tops ds hd cr hcr Q Finset.subset_union_left).trans hc)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q Finset.subset_union_right ∅ (fun x => zSign ^ x.2)]
  refine expectedValue_mono _ fun g => ?_
  rw [evalWithAnswerFn_countBlocks]
  apply pow_le_pow_right₀ one_le_zSign
  unfold guardCharge
  dsimp only
  split
  · exact hg _ (by assumption)
  · exact hh _

structure Prices : Prop where
  top : TopList 3744996 topLimit
  ht : ∀ l, l < 3 → HTList l
  fts : ∀ s, s < 3 → FList s

/-- SEC's conditional failure statements reduce to these empty-cache laws. -/
structure EmptyLaws : Prop where
  ht : ∀ l, l < 3 → ∀ p ends cr, cr < htCarryT (l+1) →
    CapU.OfferLaw (l+1) cr (upOf p l ends) (htShape l) (htHeight l) ∅
  fts : ∀ p tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) → ∀ cr, cr < htCarryT 0 →
    CapU.OfferLaw 0 cr (upF p tops ds) (ftsShape p.uLog) (p.uLog+2) ∅

theorem empty_of (e : CapU.EmptyOffers) : EmptyLaws where
  ht l hl p ends cr hcr := e.ht l _ hl (tree_lt l p) ends _ _ cr hcr
  fts p tops ds hd cr hcr := by
    have hu := sh_lt p
    exact e.fts p.nat p.uLog (Nat.le_add_right _ _) (by unfold HTPos.uLog; omega)
      tops ds hd _ _ cr hcr

theorem emptyLaws : EmptyLaws := empty_of emptyOffers

theorem laws_of (e : EmptyLaws) : Laws where
  ht l hl p ends cr hcr ch fr :=
    (ht_offer_law_iff l (htTree l p.nat) hl ends (htTree (l+1) p.nat) (p.leafAt (l+1)) cr ch fr).mpr
      (e.ht l hl p ends cr hcr)
  fts p tops ds hd cr hcr ch fr := by
    have hu := sh_lt p
    exact (fts_offer_law_iff p.nat p.uLog (Nat.le_add_right _ _) (by unfold HTPos.uLog; omega)
      tops ds hd (htTree 0 p.nat) (p.leafAt 0) cr ch fr).mpr (e.fts p tops ds hd cr hcr)

end Next60.Cost
