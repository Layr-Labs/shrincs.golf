import ShrincsGolfCandidate.Match.UnsentInteger

/-! Closed checks for the mixed depths of HT layer one. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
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

-- Group the numerical proofs by grid so Lean can reuse the same worker
-- across kernel reductions. Each check still has its own proof.
mutual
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
end

mutual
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
end

mutual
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
end

mutual
  theorem monoU9_1 : segment faceU9 (later faceU9) 3000 1 = true := by decide +kernel
  theorem monoU9_3001 : segment faceU9 (later faceU9) 3000 3001 = true := by decide +kernel
  theorem monoU9_6001 : segment faceU9 (later faceU9) 2757 6001 = true := by decide +kernel
end

mutual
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
end

mutual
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
end

mutual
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
end

mutual
  theorem monoU16_1 : segment faceU16 (later faceU16) 3000 1 = true := by decide +kernel
  theorem monoU16_3001 : segment faceU16 (later faceU16) 3000 3001 = true := by decide +kernel
  theorem monoU16_6001 : segment faceU16 (later faceU16) 2757 6001 = true := by decide +kernel
end

end
end Next60.Cost.Fraction
