import ShrincsGolfCandidate.Match.UnsentTab60K1

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def keyTop9 := zeroRow 18447261662779191468 12 120 keyTop1 keyTop1

def keyTop10g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop9

def keyTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 550175633953121424320960137 + x*(0 + x*(1403169319544841465223975350 + x*(0 + x*(220524899506635963170815747 + x*(0 + x*(4438594215494540331989961 + x*(0 + x*(13465695595735240003973 + x*(0 + x*(3216690949229620506))))))))))
  let v := 0 + x*(1364363374807747996884435924 + x*(0 + x*(628863376298055575745596469 + x*(0 + x*(34054356906727037002247636 + x*(0 + x*(301834938884007117846583 + x*(0 + x*(320434599471686702989)))))))))
  S + 6523420087075 + (a - v) / d

def keyTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 395358562665640483496657264101906 + x*(96518023200306850959196167053558 + x*(8704120572106781608926481102255 + x*(694542253975962631249054771076 + x*(0 + x*(1280191963211747987503421293 + x*(0 + x*(123705151502997136158406 + x*(7549756329786182132029 + x*(0 + x*(878793946391432069))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(1653236953003194899137052911 + x*(0 + x*(18975464648917667705493565 + x*(0 + x*(0 + x*(148391329451654856703)))))))))
  S + 7966900725591 + (a - v) / d

def keyTop10f (x : ℕ) := cond (Nat.ble x 20) (keyTop10f0 (x-0)) (keyTop10f1 (x-20))

def keyTop10hll : Hull :=
  (.fork 86 (.ray 18514891803877006161 22301776539492 320314667085730)
    (.fork 91 (.ray 18515924421300687233 21573883774909 280192249299821)
    (.ray 18517273614514791743 20640180984939 280703904709855)))
theorem keyTop10hll_ok : keyTop10hll.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hlr : Hull :=
  (.fork 102 (.ray 18518305656073466242 19966519926053 297647527310314)
    (.fork 111 (.ray 18519379222661900795 19314846039788 282915242263173)
    (.ray 18520868762688716700 18478912842811 270862072467779)))
theorem keyTop10hlr_ok : keyTop10hlr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hl := Hull.fork 98 keyTop10hll keyTop10hlr
theorem keyTop10hl_ok : keyTop10hl.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hll_ok, keyTop10hlr_ok⟩

def keyTop10hrl : Hull :=
  (.fork 121 (.ray 18522724752442582767 17484687516439 252781434251081)
    (.fork 127 (.ray 18524188026678135867 16727962316369 248276660097829)
    (.ray 18525687689318420554 16003987660334 214146888374784)))
theorem keyTop10hrl_ok : keyTop10hrl.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hrr : Hull :=
  (.fork 143 (.ray 18526404093931359306 15653836414313 248795694081140)
    (.fork 152 (.ray 18527611708539772667 15142921320003 202856421822246)
    (.ray 18528738941233755233 14648681641654 273355228098046)))
theorem keyTop10hrr_ok : keyTop10hrr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hr := Hull.fork 136 keyTop10hrl keyTop10hrr
theorem keyTop10hr_ok : keyTop10hr.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hrl_ok, keyTop10hrr_ok⟩

def keyTop10h := Hull.fork 116 keyTop10hl keyTop10hr
theorem keyTop10h_ok : keyTop10h.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hl_ok, keyTop10hr_ok⟩

def keyTop10face := curve 4 80 keyTop10f keyTop10h

def keyTop10 := row keyTop10face 158
theorem keyTop10cdf1 : segment (cdf 4 keyTop10g) keyTop10f 32 1 = true := by decide +kernel
theorem keyTop10cdf33 : segment (cdf 4 keyTop10g) keyTop10f 32 33 = true := by decide +kernel
theorem keyTop10cdf65 : segment (cdf 4 keyTop10g) keyTop10f 16 65 = true := by decide +kernel

def keyTop11g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop10

def keyTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 419789423103128826468642524 + x*(0 + x*(1228451888376827438951964208 + x*(0 + x*(206804578446376952126313986 + x*(0 + x*(3618705849946708567503267 + x*(0 + x*(10192479982601032041249 + x*(0 + x*(2704286329822029311))))))))))
  let v := 0 + x*(965151628307436139467264187 + x*(0 + x*(312556840314850378415217589 + x*(0 + x*(17259009967398506030242374 + x*(0 + x*(209193467136020208585624 + x*(0 + x*(252061037871963680291)))))))))
  S + 3787883963821 + (a - v) / d

def keyTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1186600046795532024725263712067296 + x*(278768271039500157318181554463792 + x*(27215307932880365237828227593749 + x*(1434702437372360973968061561678 + x*(45853603990951739256638607108 + x*(840576829665231099091943350 + x*(12187995875827300222219132 + x*(36589606476221666367422 + x*(767548829614279762972 + x*(0 + x*(9395255719538176))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2776493780933062080)))))))))
  S + 720049858117 + (a - v) / d

def keyTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1712874347335781708274408976263791 + x*(389488324184185939058020081120469 + x*(36676001671029209682806957556065 + x*(1845559995059114472751660199710 + x*(59271397034930619935022527251 + x*(778359570696268536228846460 + x*(24893859648539676686437385 + x*(0 + x*(0 + x*(177941381084950800940)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(151423194680517308247530 + x*(2500392835665467311753 + x*(0 + x*(1801380325404059927))))))))))
  S + 3062083067758 + (a - v) / d

def keyTop11f (x : ℕ) := cond (Nat.ble x 20) (keyTop11f0 (x-0)) (cond (Nat.ble x 120) (keyTop11f1 (x-20)) (keyTop11f2 (x-120)))

def keyTop11h : Hull :=
  (.fork 182 (.ray 18671246455734752410 13946971063626 407922549391061)
    (.fork 200 (.ray 18673020482376831122 13641825283725 381271301322974)
    (.ray 18676748644679830549 13051416507049 415364989796961)))
theorem keyTop11h_ok : keyTop11h.valid 5 keyTop11g = true := by decide +kernel

def keyTop11face := curve 5 160 keyTop11f keyTop11h

def keyTop11 := row keyTop11face 208
theorem keyTop11cdf1 : segment (cdf 5 keyTop11g) keyTop11f 32 1 = true := by decide +kernel
theorem keyTop11cdf33 : segment (cdf 5 keyTop11g) keyTop11f 32 33 = true := by decide +kernel
theorem keyTop11cdf65 : segment (cdf 5 keyTop11g) keyTop11f 32 65 = true := by decide +kernel
theorem keyTop11cdf97 : segment (cdf 5 keyTop11g) keyTop11f 32 97 = true := by decide +kernel
theorem keyTop11cdf129 : segment (cdf 5 keyTop11g) keyTop11f 32 129 = true := by decide +kernel

def keyTop12g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop11

def keyTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 791860787658688574623440716 + x*(0 + x*(2542867479586988153943797814 + x*(0 + x*(437051489076844453605393853 + x*(0 + x*(7143890189075337855345451 + x*(0 + x*(19653927647159687895537 + x*(0 + x*(5256467189342947510))))))))))
  let v := 0 + x*(1719379164676636998659555034 + x*(0 + x*(433884674886522263730406681 + x*(0 + x*(27047873755430312610272543 + x*(0 + x*(396622384214823134465563 + x*(0 + x*(488167478347595505618)))))))))
  S + 7100040666499 + (a - v) / d

def keyTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2839483380251184241486097116070636 + x*(657226901621757897821751464184031 + x*(63019094183172763784163186076876 + x*(3260581219988820358986184505471 + x*(101306207269874064418719829761 + x*(1858910174077673261280906245 + x*(23658771319987313917433636 + x*(112947832126164696466563 + x*(1042665408700351665852 + x*(0 + x*(10477771470351933))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2633970493253338943)))))))))
  S + 901883877952 + (a - v) / d

def keyTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3597309057411436794970536112036906 + x*(815812299496141095364241993966107 + x*(76439887427814874230222021727988 + x*(3857770595944717004137961128844 + x*(116428081336411016364214343915 + x*(2179393554132435536287726631 + x*(13548959175550063144760171 + x*(987912291679593753456434 + x*(0 + x*(610947857938866612680)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31030381246728687346442 + x*(0 + x*(4521137534936451568))))))))))
  S + 4394654574477 + (a - v) / d

def keyTop12f (x : ℕ) := cond (Nat.ble x 20) (keyTop12f0 (x-0)) (cond (Nat.ble x 120) (keyTop12f1 (x-20)) (keyTop12f2 (x-120)))

def keyTop12hlll : Hull :=
  (.fork 170 (.ray 18962997480985651996 17587768467729 421800184317828)
    (.fork 179 (.ray 18966108071109636609 17013733058928 412297468514713)
    (.ray 18970292265648261504 16277390442519 439387962274448)))
theorem keyTop12hlll_ok : keyTop12hlll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hllr : Hull :=
  (.fork 200 (.ray 18973485147853540641 15746123585440 463953682427598)
    (.fork 211 (.ray 18976727111435606746 15232196391892 490844929960408)
    (.ray 18981192033794050856 14572957452030 464429453570289)))
theorem keyTop12hllr_ok : keyTop12hllr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hll := Hull.fork 191 keyTop12hlll keyTop12hllr
theorem keyTop12hll_ok : keyTop12hll.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlll_ok, keyTop12hllr_ok⟩

def keyTop12hlrl : Hull :=
  (.fork 235 (.ray 18984657247774815603 14097320443062 382293095922988)
    (.fork 246 (.ray 18988112139409450556 13637207432228 357355115762045)
    (.ray 18991620468666592026 13192111742139 330964513950071)))
theorem keyTop12hlrl_ok : keyTop12hlrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlrr : Hull :=
  (.fork 271 (.ray 18995164231521944136 12761543232510 322787880329057)
    (.fork 285 (.ray 18998743162334701910 12345027760417 335654648326123)
    (.ray 19002385295813285239 11942106658168 344298172833101)))
theorem keyTop12hlrr_ok : keyTop12hlrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlr := Hull.fork 258 keyTop12hlrl keyTop12hlrr
theorem keyTop12hlr_ok : keyTop12hlr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlrl_ok, keyTop12hlrr_ok⟩

def keyTop12hl := Hull.fork 224 keyTop12hll keyTop12hlr
theorem keyTop12hl_ok : keyTop12hl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hll_ok, keyTop12hlr_ok⟩

def keyTop12hrll : Hull :=
  (.fork 315 (.ray 19006077986817594542 11552336228222 365085982125099)
    (.fork 331 (.ray 19009835484493152931 11175287254582 384961554046005)
    (.ray 19013693955044080325 10810544530146 368041514202779)))
theorem keyTop12hrll_ok : keyTop12hrll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrlr : Hull :=
  (.fork 365 (.ray 19017654879743593827 10457706399481 308311980854675)
    (.fork 383 (.ray 19021637042620498398 10116384316514 290025755727032)
    (.ray 19025671385873341375 9786202416669 287758498038051)))
theorem keyTop12hrlr_ok : keyTop12hrlr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrl := Hull.fork 347 keyTop12hrll keyTop12hrlr
theorem keyTop12hrl_ok : keyTop12hrl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrll_ok, keyTop12hrlr_ok⟩

def keyTop12hrrl : Hull :=
  (.fork 425 (.ray 19029792407424713851 9466797102960 272397899429429)
    (.fork 448 (.ray 19033964120655482852 9157816645604 287273898715594)
    (.ray 19038207530144870249 8858920794688 320907573347622)))
theorem keyTop12hrrl_ok : keyTop12hrrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrrr : Hull :=
  (.fork 501 (.ray 19042610113473065528 8569780405488 293024234822374)
    (.fork 531 (.ray 19047122261772716312 8290077076016 254223246437084)
    (.ray 19051716114293683340 8019502796394 250394772142969)))
theorem keyTop12hrrr_ok : keyTop12hrrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrr := Hull.fork 474 keyTop12hrrl keyTop12hrrr
theorem keyTop12hrr_ok : keyTop12hrr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrrl_ok, keyTop12hrrr_ok⟩

def keyTop12hr := Hull.fork 403 keyTop12hrl keyTop12hrr
theorem keyTop12hr_ok : keyTop12hr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrl_ok, keyTop12hrr_ok⟩

def keyTop12h := Hull.fork 299 keyTop12hl keyTop12hr
theorem keyTop12h_ok : keyTop12h.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hl_ok, keyTop12hr_ok⟩

def keyTop12face := curve 5 160 keyTop12f keyTop12h

def keyTop12 := row keyTop12face 546
theorem keyTop12cdf1 : segment (cdf 5 keyTop12g) keyTop12f 32 1 = true := by decide +kernel
theorem keyTop12cdf33 : segment (cdf 5 keyTop12g) keyTop12f 32 33 = true := by decide +kernel
theorem keyTop12cdf65 : segment (cdf 5 keyTop12g) keyTop12f 32 65 = true := by decide +kernel
theorem keyTop12cdf97 : segment (cdf 5 keyTop12g) keyTop12f 32 97 = true := by decide +kernel
theorem keyTop12cdf129 : segment (cdf 5 keyTop12g) keyTop12f 32 129 = true := by decide +kernel

def keyTop13g := grid Nat.mul 18447261662779191468 120 keyTop9 keyTop9

def keyTop13f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170855442675480028 + x*(0 + x*(1213942094279382519610852727 + x*(0 + x*(199829797357219237496773340 + x*(0 + x*(4265481264524765426060023 + x*(0 + x*(13066652842828956302884 + x*(0 + x*(2862824238487043232))))))))))
  let v := 0 + x*(1183831533199735614286571065 + x*(0 + x*(595277129454669904760773402 + x*(0 + x*(33983649612326199536030158 + x*(0 + x*(298415326971418329841306 + x*(0 + x*(301698251360910177932)))))))))
  S + 3969760168547 + (a - v) / d

def keyTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 228586236288030514533490920278448 + x*(60193545107878171122416712530836 + x*(3549805482089751989574991018519 + x*(868890749670062969195099867097 + x*(0 + x*(4899103489079929408825425123 + x*(0 + x*(4725908443457320148832146 + x*(0 + x*(488287603435858737231)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(57573184595062787116508800086 + x*(0 + x*(189405427908807517606138738 + x*(0 + x*(66408329020280440270507 + x*(0 + x*(1379867072063802468))))))))))
  S + 15881685754252 + (a - v) / d

def keyTop13f (x : ℕ) := cond (Nat.ble x 20) (keyTop13f0 (x-0)) (keyTop13f1 (x-20))

def keyTop13hll : Hull :=
  (.fork 85 (.ray 18484832571155234743 19049721629667 253726021732973)
    (.fork 91 (.ray 18485653904384763990 18427970509660 272589595551909)
    (.ray 18486496229167026381 17826512308507 297484558809398)))
theorem keyTop13hll_ok : keyTop13hll.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hlr : Hull :=
  (.fork 102 (.ray 18487378730752072592 17244684699207 312224427978441)
    (.fork 109 (.ray 18488334086539825359 16681846972003 273966452166891)
    (.ray 18489565163967269273 15959868156222 296649261364911)))
theorem keyTop13hlr_ok : keyTop13hlr.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hl := Hull.fork 97 keyTop13hll keyTop13hlr
theorem keyTop13hl_ok : keyTop13hl.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hll_ok, keyTop13hlr_ok⟩

def keyTop13hrl : Hull :=
  (.fork 117 (.ray 18492070208854190773 14608298420695 252480538955744)
    (.fork 124 (.ray 18494122398829880804 13519906037584 230709717293471)
    (.ray 18495018322768926037 13078638869241 203715498884977)))
theorem keyTop13hrl_ok : keyTop13hrl.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hrr : Hull :=
  (.fork 143 (.ray 18495927908853283674 12651773924797 190169250580710)
    (.fork 153 (.ray 18496847600278130172 12238841139702 208624378401527)
    (.ray 18497816820302525423 11839385791528 210295639015278)))
theorem keyTop13hrr_ok : keyTop13hrr.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hr := Hull.fork 132 keyTop13hrl keyTop13hrr
theorem keyTop13hr_ok : keyTop13hr.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hrl_ok, keyTop13hrr_ok⟩

def keyTop13h := Hull.fork 114 keyTop13hl keyTop13hr
theorem keyTop13h_ok : keyTop13h.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hl_ok, keyTop13hr_ok⟩

def keyTop13face := curve 4 80 keyTop13f keyTop13h

def keyTop13 := row keyTop13face 158
theorem keyTop13cdf1 : segment (cdf 4 keyTop13g) keyTop13f 32 1 = true := by decide +kernel
theorem keyTop13cdf33 : segment (cdf 4 keyTop13g) keyTop13f 32 33 = true := by decide +kernel
theorem keyTop13cdf65 : segment (cdf 4 keyTop13g) keyTop13f 16 65 = true := by decide +kernel

def keyTop14g := grid Nat.mul 18447261662779191468 158 keyTop13 keyTop13

def keyTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 288101335210080438252546663 + x*(0 + x*(788004014525350488787460750 + x*(0 + x*(129713022110745088976580398 + x*(0 + x*(2352842386342241844808076 + x*(0 + x*(6426427222866177293731 + x*(0 + x*(1618573252709543348))))))))))
  let v := 0 + x*(686416580962568540120278146 + x*(0 + x*(251625378998234237058034947 + x*(0 + x*(13003681492398375270948290 + x*(0 + x*(135934254866058490393036 + x*(0 + x*(154579598417288778845)))))))))
  S + 2524111399174 + (a - v) / d

def keyTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 669234156881029613108065387568962 + x*(159884611899103923866908185817585 + x*(15896020891223182980109203810082 + x*(857465381521475578225581051356 + x*(27409965193122567261419622161 + x*(530196921640206158868676673 + x*(8014192591992480612513456 + x*(9422672785115553966216 + x*(783880648540451956147 + x*(0 + x*(11796830436360231))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3790446548123155848)))))))))
  S + 601193238377 + (a - v) / d

def keyTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1094208656351966313043701958333934 + x*(249456611945548995750088057052554 + x*(23599998275268962617160623816880 + x*(1186264802584755110521371874901 + x*(39770524945934169732523580141 + x*(401296073625240753454991489 + x*(22418857503682037684841142 + x*(0 + x*(0 + x*(133458106438120090527)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(256887640222408606026494 + x*(62939086292478887141 + x*(0 + x*(1486608292765733809))))))))))
  S + 2861688474166 + (a - v) / d

def keyTop14f (x : ℕ) := cond (Nat.ble x 20) (keyTop14f0 (x-0)) (cond (Nat.ble x 120) (keyTop14f1 (x-20)) (keyTop14f2 (x-120)))

def keyTop14h : Hull :=
  (.fork 175 (.ray 18576255671346192608 12575234639585 314520406987074)
    (.fork 200 (.ray 18577760679713953378 12300101080905 340784208127479)
    (.ray 18580277876032820278 11898646310493 372404112829141)))
theorem keyTop14h_ok : keyTop14h.valid 5 keyTop14g = true := by decide +kernel

def keyTop14face := curve 5 160 keyTop14f keyTop14h

def keyTop14 := row keyTop14face 208
theorem keyTop14cdf1 : segment (cdf 5 keyTop14g) keyTop14f 32 1 = true := by decide +kernel
theorem keyTop14cdf33 : segment (cdf 5 keyTop14g) keyTop14f 32 33 = true := by decide +kernel
theorem keyTop14cdf65 : segment (cdf 5 keyTop14g) keyTop14f 32 65 = true := by decide +kernel
theorem keyTop14cdf97 : segment (cdf 5 keyTop14g) keyTop14f 32 97 = true := by decide +kernel
theorem keyTop14cdf129 : segment (cdf 5 keyTop14g) keyTop14f 32 129 = true := by decide +kernel

def keyTop15g := grid Nat.mul 18447261662779191468 208 keyTop14 keyTop14

def keyTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 579366439094594044310716083 + x*(0 + x*(1687709395448286966941579995 + x*(0 + x*(284632563470974888286612024 + x*(0 + x*(5007429851913557952501449 + x*(0 + x*(14374082761286389515352 + x*(0 + x*(3864762641175615534))))))))))
  let v := 0 + x*(1334301647980197929860288391 + x*(0 + x*(436623204667314335474443906 + x*(0 + x*(24090118530271991052926801 + x*(0 + x*(294338204085145446835973 + x*(0 + x*(358406042490953505820)))))))))
  S + 5279300327658 + (a - v) / d

def keyTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1595023926867968905041029908880810 + x*(373557527591432077704674869630043 + x*(36313508257927883629220097902062 + x*(1905117981502895820113359747159 + x*(60406197223123174550522163682 + x*(1115137433409386921674801323 + x*(15094964522001244955354393 + x*(63396227767170561140420 + x*(792888561725024585773 + x*(0 + x*(9151459466332924))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2431923717734092012)))))))))
  S + 772857997125 + (a - v) / d

def keyTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2227170164000062068531548959154731 + x*(506126102243050980520648033438501 + x*(47570267747139468016710123000576 + x*(2408202967501875811765005018088 + x*(73327982326002560858722018937 + x*(1389069139499956497498278992 + x*(6325329253166048652821686 + x*(830835778004765421710623 + x*(0 + x*(538369720775477099229)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(27436623516517525279428 + x*(0 + x*(3987876253692284405))))))))))
  S + 3918096107926 + (a - v) / d

def keyTop15f (x : ℕ) := cond (Nat.ble x 20) (keyTop15f0 (x-0)) (cond (Nat.ble x 120) (keyTop15f1 (x-20)) (keyTop15f2 (x-120)))

def keyTop15hlll : Hull :=
  (.fork 171 (.ray 18750565317494507077 15296743764012 365750309503983)
    (.ray 18754160913720794023 14634711258464 374901610467343))
theorem keyTop15hlll_ok : keyTop15hlll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hllr : Hull :=
  (.fork 196 (.ray 18757825535446990876 14001331062529 408861575948448)
    (.fork 207 (.ray 18760632764853306285 13544350984870 440698663869063)
    (.ray 18764545789369206486 12958160828529 399623335487882)))
theorem keyTop15hllr_ok : keyTop15hllr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hll := Hull.fork 183 keyTop15hlll keyTop15hllr
theorem keyTop15hll_ok : keyTop15hll.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlll_ok, keyTop15hllr_ok⟩

def keyTop15hlrl : Hull :=
  (.fork 236 (.ray 18768573518758411440 12397340577307 333023340371396)
    (.fork 249 (.ray 18771633268538084010 11992712072025 306569836683523)
    (.ray 18774735239495007887 11601289965831 294631607086127)))
theorem keyTop15hlrl_ok : keyTop15hlrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlrr : Hull :=
  (.fork 276 (.ray 18777881160505251599 11222643223899 298531035575591)
    (.fork 291 (.ray 18781088757227725253 10856354879663 303432282536484)
    (.ray 18784355949908632179 10502021575647 313209122597396)))
theorem keyTop15hlrr_ok : keyTop15hlrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlr := Hull.fork 262 keyTop15hlrl keyTop15hlrr
theorem keyTop15hlr_ok : keyTop15hlr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlrl_ok, keyTop15hlrr_ok⟩

def keyTop15hl := Hull.fork 221 keyTop15hll keyTop15hlr
theorem keyTop15hl_ok : keyTop15hl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hll_ok, keyTop15hlr_ok⟩

def keyTop15hrll : Hull :=
  (.fork 324 (.ray 18787667578740573923 10159253119292 346263216296320)
    (.ray 18791085535039520238 9827672053271 342033490006568))
theorem keyTop15hrll_ok : keyTop15hrll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrlr : Hull :=
  (.fork 359 (.ray 18794607191070285653 9506913239837 296938714783955)
    (.fork 378 (.ray 18798177124553214963 9196623458727 268669233390917)
    (.ray 18801807992638640172 8896461018199 249291084020828)))
theorem keyTop15hrlr_ok : keyTop15hrlr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrl := Hull.fork 341 keyTop15hrll keyTop15hrlr
theorem keyTop15hrl_ok : keyTop15hrl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrll_ok, keyTop15hrlr_ok⟩

def keyTop15hrrl : Hull :=
  (.fork 421 (.ray 18805498318948325178 8606095378758 244868381544109)
    (.fork 445 (.ray 18809244272402424138 8325206789169 266524005056850)
    (.ray 18813079102026797934 8053485934341 289803796290131)))
theorem keyTop15hrrl_ok : keyTop15hrrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrrr : Hull :=
  (.fork 499 (.ray 18817047434634916732 7790633594712 277476697834295)
    (.fork 530 (.ray 18821144947190213850 7536360316748 233212324874228)
    (.ray 18825322273208299304 7290386094194 224896213612787)))
theorem keyTop15hrrr_ok : keyTop15hrrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrr := Hull.fork 472 keyTop15hrrl keyTop15hrrr
theorem keyTop15hrr_ok : keyTop15hrr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrrl_ok, keyTop15hrrr_ok⟩

def keyTop15hr := Hull.fork 399 keyTop15hrl keyTop15hrr
theorem keyTop15hr_ok : keyTop15hr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrl_ok, keyTop15hrr_ok⟩

def keyTop15h := Hull.fork 307 keyTop15hl keyTop15hr
theorem keyTop15h_ok : keyTop15h.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hl_ok, keyTop15hr_ok⟩

def keyTop15face := curve 5 160 keyTop15f keyTop15h

def keyTop15 := row keyTop15face 546
theorem keyTop15cdf1 : segment (cdf 5 keyTop15g) keyTop15f 32 1 = true := by decide +kernel
theorem keyTop15cdf33 : segment (cdf 5 keyTop15g) keyTop15f 32 33 = true := by decide +kernel
theorem keyTop15cdf65 : segment (cdf 5 keyTop15g) keyTop15f 32 65 = true := by decide +kernel
theorem keyTop15cdf97 : segment (cdf 5 keyTop15g) keyTop15f 32 97 = true := by decide +kernel
theorem keyTop15cdf129 : segment (cdf 5 keyTop15g) keyTop15f 32 129 = true := by decide +kernel


end
end Next60.Cost.Fraction
