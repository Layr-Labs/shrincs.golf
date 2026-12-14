import ShrincsGolfCandidate.Match.UnsentTab60B
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000
def signTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 24104513774905887561624098946389 + x*(6346314956970480959858109869456 + x*(374590428245817272956200303308 + x*(91522339626053073007163988002 + x*(0 + x*(515725004597569971503120499 + x*(0 + x*(497368173928986714151788 + x*(0 + x*(51373865368867520664)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(6059486337346766752126965173 + x*(0 + x*(19935273378117298931618099 + x*(0 + x*(6988104894868376830943 + x*(0 + x*(145142322836180952))))))))))
  S + 1672182855067 + (a - v) / d

def signTop13f (x : ℕ) := cond (Nat.ble x 20) (signTop13f0 (x-0)) (signTop13f1 (x-20))

def signTop13hll : Hull :=
  (.fork 85 (.ray 18450755947532165514 2009025991925 26726121522647)
    (.fork 91 (.ray 18450842567160432666 1943454736613 28236577948026)
    (.ray 18450930767633341603 1880023617636 31091991876409)))
theorem signTop13hll_ok : signTop13hll.valid 4 signTop13g = true := by decide +kernel

def signTop13hlr : Hull :=
  (.fork 104 (.ray 18451059547597159219 1798657493886 28288006470160)
    (.fork 110 (.ray 18451157354206300354 1739952315245 27784114171784)
    (.ray 18451286227186308176 1664648380723 30933545141885)))
theorem signTop13hlr_ok : signTop13hlr.valid 4 signTop13g = true := by decide +kernel

def signTop13hl := Hull.fork 97 signTop13hll signTop13hlr
theorem signTop13hl_ok : signTop13hl.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hll_ok, signTop13hlr_ok⟩

def signTop13hrl : Hull :=
  (.fork 119 (.ray 18451644535145332306 1473946500167 22129374832216)
    (.fork 126 (.ray 18451767125539669066 1410155113607 20298686714412)
    (.ray 18451857481125798857 1364130004248 21839552335701)))
theorem signTop13hrl_ok : signTop13hrl.valid 4 signTop13g = true := by decide +kernel

def signTop13hrr : Hull :=
  (.fork 145 (.ray 18451953901361335555 1319607077643 20770669514809)
    (.fork 155 (.ray 18452049838332066350 1276537305052 24357374740882)
    (.ray 18452156153427544613 1234873257956 20924012078731)))
theorem signTop13hrr_ok : signTop13hrr.valid 4 signTop13g = true := by decide +kernel

def signTop13hr := Hull.fork 135 signTop13hrl signTop13hrr
theorem signTop13hr_ok : signTop13hr.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hrl_ok, signTop13hrr_ok⟩

def signTop13h := Hull.fork 115 signTop13hl signTop13hr
theorem signTop13h_ok : signTop13h.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hl_ok, signTop13hr_ok⟩

def signTop13face := curve 4 80 signTop13f signTop13h

def signTop13 := row signTop13face 158
theorem signTop13cdf1 : segment (cdf 4 signTop13g) signTop13f 32 1 = true := by decide +kernel
theorem signTop13cdf33 : segment (cdf 4 signTop13g) signTop13f 32 33 = true := by decide +kernel
theorem signTop13cdf65 : segment (cdf 4 signTop13g) signTop13f 16 65 = true := by decide +kernel

def signTop14g := grid Nat.mul 18446798701602677395 158 signTop13 signTop13

def signTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 30322321819489780294498919 + x*(0 + x*(82954797525749738610164946 + x*(0 + x*(13655827252194005463054436 + x*(0 + x*(247657298735374148381504 + x*(0 + x*(676476603753692423082 + x*(0 + x*(170400192521331293))))))))))
  let v := 0 + x*(72238701430397343934733006 + x*(0 + x*(26471619805774973045453598 + x*(0 + x*(1368332430036810556585192 + x*(0 + x*(14309383199429703807524 + x*(0 + x*(16273157631649778102)))))))))
  S + 265614119094 + (a - v) / d

def signTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 70449386577347089036661908865706 + x*(16828446324845782790444135827567 + x*(1672807045814075599985240698377 + x*(90218338747391137972760210021 + x*(2882894606543123043104928885 + x*(55772263025767062011346182 + x*(841409770897821871977695 + x*(1010389125647487063573 + x*(82042385723878713025 + x*(0 + x*(1233598089593802))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(396343668612789518)))))))))
  S + 62925523495 + (a - v) / d

def signTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 114997372530103587590368842822582 + x*(26215831617329866703650905963434 + x*(2479961188345236545547826073908 + x*(124659394257924471274132627041 + x*(4176130793493943856739020710 + x*(42356949626849029146301928 + x*(2343617011622836103955810 + x*(0 + x*(0 + x*(13998574509760936932)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(26682285504695681474366 + x*(10048937768708989358 + x*(0 + x*(155676271525049288))))))))))
  S + 299198366841 + (a - v) / d

def signTop14f (x : ℕ) := cond (Nat.ble x 20) (signTop14f0 (x-0)) (cond (Nat.ble x 120) (signTop14f1 (x-20)) (signTop14f2 (x-120)))

def signTop14h : Hull :=
  (.fork 182 (.ray 18460404520143588615 1309477764301 36150517059047)
    (.fork 203 (.ray 18460568487032951553 1280827700296 36497525400875)
    (.ray 18461017396691115317 1211915024037 33599030247804)))
theorem signTop14h_ok : signTop14h.valid 5 signTop14g = true := by decide +kernel

def signTop14face := curve 5 160 signTop14f signTop14h

def signTop14 := row signTop14face 208
theorem signTop14cdf1 : segment (cdf 5 signTop14g) signTop14f 32 1 = true := by decide +kernel
theorem signTop14cdf33 : segment (cdf 5 signTop14g) signTop14f 32 33 = true := by decide +kernel
theorem signTop14cdf65 : segment (cdf 5 signTop14g) signTop14f 32 65 = true := by decide +kernel
theorem signTop14cdf97 : segment (cdf 5 signTop14g) signTop14f 32 97 = true := by decide +kernel
theorem signTop14cdf129 : segment (cdf 5 signTop14g) signTop14f 32 129 = true := by decide +kernel

def signTop15g := grid Nat.mul 18446798701602677395 208 signTop14 signTop14

def signTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 60654255919715109272563347 + x*(0 + x*(176834101019814791944574231 + x*(0 + x*(29827498616480788866633778 + x*(0 + x*(524356193607340234535153 + x*(0 + x*(1504715694015166725972 + x*(0 + x*(404567846139865034))))))))))
  let v := 0 + x*(139630015869612249675524579 + x*(0 + x*(45609057474094417866350321 + x*(0 + x*(2518455317249192032734378 + x*(0 + x*(30811440115639931636323 + x*(0 + x*(37518964311375726674)))))))))
  S + 552548542910 + (a - v) / d

def signTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 167305193343256690946396535326223 + x*(39174406625755667514089606823530 + x*(3807069359106638978405288646002 + x*(199671639550435741946250373780 + x*(6327710897043391720938232544 + x*(116805589105145515618755940 + x*(1578194614773211174866188 + x*(6656558499164430116544 + x*(82462405316007016163 + x*(0 + x*(948144923033883))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(251743374977118657)))))))))
  S + 80190238713 + (a - v) / d

def signTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 233047548551251230497850049846811 + x*(52956861647214355332960068774897 + x*(4976880989453941767674060286003 + x*(251924911494219109599632637791 + x*(7668923080798908951351643710 + x*(145199539013981276006156817 + x*(669874210793808939980572 + x*(86149041662761636711461 + x*(0 + x*(55774095386260943836)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2841908645953306863561 + x*(0 + x*(413153066261359968))))))))))
  S + 405938103531 + (a - v) / d

def signTop15f (x : ℕ) := cond (Nat.ble x 20) (signTop15f0 (x-0)) (cond (Nat.ble x 120) (signTop15f1 (x-20)) (signTop15f2 (x-120)))

def signTop15hlll : Hull :=
  (.fork 170 (.ray 18478588185686311853 1585900943124 37492439729458)
    (.ray 18478960504423190653 1517264245594 38451350181325))
theorem signTop15hlll_ok : signTop15hlll.valid 5 signTop15g = true := by decide +kernel

def signTop15hllr : Hull :=
  (.fork 196 (.ray 18479339877360940613 1451598096929 41926189245245)
    (.fork 210 (.ray 18479728193107861386 1388773933827 46491499508000)
    (.ray 18480137090771817167 1328668757115 40458523626192)))
theorem signTop15hllr_ok : signTop15hllr.valid 5 signTop15g = true := by decide +kernel

def signTop15hll := Hull.fork 183 signTop15hlll signTop15hllr
theorem signTop15hll_ok : signTop15hll.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlll_ok, signTop15hllr_ok⟩

def signTop15hlrl : Hull :=
  (.fork 236 (.ray 18480450709217826389 1285303226431 34915722843132)
    (.fork 252 (.ray 18480872600517129863 1229676190474 32286542474195)
    (.ray 18481195889887057958 1189541611947 30208263191020)))
theorem signTop15hlrl_ok : signTop15hlrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hlrr : Hull :=
  (.fork 280 (.ray 18481522504257192659 1150716959078 30948908561361)
    (.fork 295 (.ray 18481856462881413048 1113159478080 30735525832804)
    (.ray 18482194490845006203 1076827810579 33081203369238)))
theorem signTop15hlrr_ok : signTop15hlrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hlr := Hull.fork 266 signTop15hlrl signTop15hlrr
theorem signTop15hlr_ok : signTop15hlr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlrl_ok, signTop15hlrr_ok⟩

def signTop15hl := Hull.fork 224 signTop15hll signTop15hlr
theorem signTop15hl_ok : signTop15hl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hll_ok, signTop15hlr_ok⟩

def signTop15hrll : Hull :=
  (.fork 328 (.ray 18482538509787966795 1041681948067 36354435251722)
    (.ray 18482896137211692380 1007683187849 32921346352253))
theorem signTop15hrll_ok : signTop15hrll.valid 5 signTop15g = true := by decide +kernel

def signTop15hrlr : Hull :=
  (.fork 363 (.ray 18483261052868146542 974794090421 28521230855512)
    (.fork 382 (.ray 18483629969750593539 942978438241 26773600570695)
    (.ray 18484005869652437239 912201195848 25178482860105)))
theorem signTop15hrlr_ok : signTop15hrlr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrl := Hull.fork 345 signTop15hrll signTop15hrlr
theorem signTop15hrl_ok : signTop15hrl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrll_ok, signTop15hrlr_ok⟩

def signTop15hrrl : Hull :=
  (.fork 425 (.ray 18484386989194194701 882428471279 26011652670290)
    (.fork 450 (.ray 18484776089677008676 853627478750 27250715147327)
    (.ray 18485172459292425631 825766502548 30508338162146)))
theorem signTop15hrrl_ok : signTop15hrrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hrrr : Hull :=
  (.fork 504 (.ray 18485586047900131563 798814862109 26434593491379)
    (.fork 535 (.ray 18486008421371463666 772742878232 23570372512564)
    (.ray 18486441114255554050 747521840394 22321393546495)))
theorem signTop15hrrr_ok : signTop15hrrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrr := Hull.fork 477 signTop15hrrl signTop15hrrr
theorem signTop15hrr_ok : signTop15hrr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrrl_ok, signTop15hrrr_ok⟩

def signTop15hr := Hull.fork 403 signTop15hrl signTop15hrr
theorem signTop15hr_ok : signTop15hr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrl_ok, signTop15hrr_ok⟩

def signTop15h := Hull.fork 311 signTop15hl signTop15hr
theorem signTop15h_ok : signTop15h.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hl_ok, signTop15hr_ok⟩

def signTop15face := curve 5 160 signTop15f signTop15h

def signTop15 := row signTop15face 546
theorem signTop15cdf1 : segment (cdf 5 signTop15g) signTop15f 32 1 = true := by decide +kernel
theorem signTop15cdf33 : segment (cdf 5 signTop15g) signTop15f 32 33 = true := by decide +kernel
theorem signTop15cdf65 : segment (cdf 5 signTop15g) signTop15f 32 65 = true := by decide +kernel
theorem signTop15cdf97 : segment (cdf 5 signTop15g) signTop15f 32 97 = true := by decide +kernel
theorem signTop15cdf129 : segment (cdf 5 signTop15g) signTop15f 32 129 = true := by decide +kernel

def signTop16g := grid Nat.mul 18446798701602677395 546 signTop12 signTop15

def signTop16f (_ : ℕ) := 18516510471374841174

def signTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18518300447454248126 20167291006068 580977075056833)
    (.ray 18519661912924422398 14313063714802 609297171522309))
    (.fork 6 (.ray 18521736766247209510 9611675541962 631909485195707)
    (.ray 18523360048806020123 7370723172207 672478764530675)))
theorem signTop16hlll_ok : signTop16hlll.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrl : Hull :=
  (.fork 13 (.ray 18525954168815777052 5348137405241 291102607667394)
    (.ray 18528092849064862453 4101224612593 160612905476451))
theorem signTop16hllrl_ok : signTop16hllrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrr : Hull :=
  (.fork 25 (.ray 18529963136333597093 3287300357563 140602536422608)
    (.fork 33 (.ray 18531998627555693693 2634906561238 144730908584748)
    (.ray 18533874714221033292 2183243501155 167885892052861)))
theorem signTop16hllrr_ok : signTop16hllrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hllr := Hull.fork 18 signTop16hllrl signTop16hllrr
theorem signTop16hllr_ok : signTop16hllr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hllrl_ok, signTop16hllrr_ok⟩

def signTop16hll := Hull.fork 9 signTop16hlll signTop16hllr
theorem signTop16hll_ok : signTop16hll.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlll_ok, signTop16hllr_ok⟩

def signTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 18535790802662911656 1829122708917 191242946454689)
    (.ray 18537953813851587866 1532440097729 107715304949497))
    (.fork 89 (.ray 18540080099479019703 1298158977675 69537712074164)
    (.ray 18542175190313720962 1111926199977 71875915750129)))
theorem signTop16hlrl_ok : signTop16hlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrl : Hull :=
  (.fork 142 (.ray 18544270209492517576 963003253222 88351050401818)
    (.ray 18546286905586723304 852681738181 59967495457176))
theorem signTop16hlrrl_ok : signTop16hlrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrr : Hull :=
  (.fork 193 (.ray 18547495296354770822 797929848867 72083014594930)
    (.fork 209 (.ray 18550326108277441590 683459514556 62463701912062)
    (.ray 18551700846997032000 632538311526 47309209768272)))
theorem signTop16hlrrr_ok : signTop16hlrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrr := Hull.fork 175 signTop16hlrrl signTop16hlrrr
theorem signTop16hlrr_ok : signTop16hlrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrrl_ok, signTop16hlrrr_ok⟩

def signTop16hlr := Hull.fork 112 signTop16hlrl signTop16hlrr
theorem signTop16hlr_ok : signTop16hlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrl_ok, signTop16hlrr_ok⟩

def signTop16hl := Hull.fork 43 signTop16hll signTop16hlr
theorem signTop16hl_ok : signTop16hl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hll_ok, signTop16hlr_ok⟩

def signTop16hrll : Hull :=
  (.fork 300 (.fork 266 (.ray 18552930487878310809 591922140136 47245419875893)
    (.ray 18554423333072203306 547820936138 53924292335802))
    (.fork 332 (.ray 18555756404753690748 512644586140 58596176867729)
    (.ray 18557152153712287691 479726958869 49357048827609)))
theorem signTop16hrll_ok : signTop16hrll.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrl : Hull :=
  (.fork 405 (.ray 18558598347944100535 448923018575 37312700156373)
    (.ray 18560088192250500656 420097042454 33767957388798))
theorem signTop16hrlrl_ok : signTop16hrlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrr : Hull :=
  (.fork 496 (.ray 18561627669006793917 393122022656 34551247176865)
    (.fork 551 (.ray 18563223627852406609 367879106679 38839262325059)
    (.ray 18564881608535294651 344257073712 45117458083340)))
theorem signTop16hrlrr_ok : signTop16hrlrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlr := Hull.fork 448 signTop16hrlrl signTop16hrlrr
theorem signTop16hrlr_ok : signTop16hrlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrlrl_ok, signTop16hrlrr_ok⟩

def signTop16hrl := Hull.fork 366 signTop16hrll signTop16hrlr
theorem signTop16hrl_ok : signTop16hrl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrll_ok, signTop16hrlr_ok⟩

def signTop16hrrl : Hull :=
  (.fork 726 (.fork 666 (.ray 18566328781849296588 325734928802 34029351257542)
    (.ray 18567815542257798020 308209335242 29602144898046))
    (.fork 793 (.ray 18569349726863352114 291626675346 27270751387829)
    (.ray 18570934098201634129 275936216230 26829795753693)))
theorem signTop16hrrl_ok : signTop16hrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrl : Hull :=
  (.fork 946 (.ray 18572567691790217132 261089954603 31025772310538)
    (.ray 18574262707998528274 247042469909 30607745856356))
theorem signTop16hrrrl_ok : signTop16hrrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrr : Hull :=
  (.fork 1167 (.ray 18576021363265041775 233750785362 23357409285260)
    (.fork 1346 (.ray 18578953741554924266 213955478530 22291465337299)
    (.ray 18582053299870229131 195836547553 25804680952263)))
theorem signTop16hrrrr_ok : signTop16hrrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrr := Hull.fork 1033 signTop16hrrrl signTop16hrrrr
theorem signTop16hrrr_ok : signTop16hrrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrrl_ok, signTop16hrrrr_ok⟩

def signTop16hrr := Hull.fork 866 signTop16hrrl signTop16hrrr
theorem signTop16hrr_ok : signTop16hrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrl_ok, signTop16hrrr_ok⟩

def signTop16hr := Hull.fork 611 signTop16hrl signTop16hrr
theorem signTop16hr_ok : signTop16hr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrl_ok, signTop16hrr_ok⟩

def signTop16h := Hull.fork 238 signTop16hl signTop16hr
theorem signTop16h_ok : signTop16h.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hl_ok, signTop16hr_ok⟩

def signTop16face := curve 7 1 signTop16f signTop16h

def signTop16 := row signTop16face 1501
theorem signTop16cdf1 : segment (cdf 7 signTop16g) signTop16f 1 1 = true := by decide +kernel

def signTop17g := grid Nat.mul 18446798701602677395 546 signTop15 signTop15

def signTop17f (_ : ℕ) := 18496325665759926879

def signTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18497941604127189948 18401342026943 539662878684898)
    (.ray 18499176870130621373 13204995136207 554128358180682))
    (.fork 6 (.ray 18501083959476070509 8867572401787 593474589668709)
    (.ray 18502593111995245590 6800106921809 637564057162747)))
theorem signTop17hlll_ok : signTop17hlll.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrl : Hull :=
  (.fork 13 (.ray 18504959419506344888 4988981645059 262114969470011)
    (.ray 18506949353259752538 3825805652346 150422393956503))
theorem signTop17hllrl_ok : signTop17hllrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrr : Hull :=
  (.fork 25 (.ray 18508613874973491022 3100647849401 135209459596403)
    (.fork 34 (.ray 18510530276086825980 2485296892229 137767783851786)
    (.ray 18512526061773298682 2014224235172 160256624102275)))
theorem signTop17hllrr_ok : signTop17hllrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hllr := Hull.fork 18 signTop17hllrl signTop17hllrr
theorem signTop17hllr_ok : signTop17hllr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hllrl_ok, signTop17hllrr_ok⟩

def signTop17hll := Hull.fork 9 signTop17hlll signTop17hllr
theorem signTop17hll_ok : signTop17hll.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlll_ok, signTop17hllr_ok⟩

def signTop17hlrl : Hull :=
  (.fork 76 (.fork 59 (.ray 18514515139142543979 1668955566015 154508873996155)
    (.ray 18516727024617392978 1382871198100 82441812584231))
    (.fork 97 (.ray 18518786655599934723 1171456335189 65877084938601)
    (.ray 18520848336766621173 1003400210318 72358564715484)))
theorem signTop17hlrl_ok : signTop17hlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrl : Hull :=
  (.fork 150 (.ray 18522771270061916621 878677866564 93860646176167)
    (.ray 18523876376939502839 822256729417 56051634318056))
theorem signTop17hlrrl_ok : signTop17hlrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrr : Hull :=
  (.fork 193 (.ray 18525029510224213190 769458472552 72531979665617)
    (.fork 210 (.ray 18527762450413216392 659072617560 58446235797319)
    (.ray 18529091746714750975 609968362142 46151605065442)))
theorem signTop17hlrrr_ok : signTop17hlrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrr := Hull.fork 174 signTop17hlrrl signTop17hlrrr
theorem signTop17hlrr_ok : signTop17hlrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrrl_ok, signTop17hlrrr_ok⟩

def signTop17hlr := Hull.fork 123 signTop17hlrl signTop17hlrr
theorem signTop17hlr_ok : signTop17hlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrl_ok, signTop17hlrr_ok⟩

def signTop17hl := Hull.fork 45 signTop17hll signTop17hlr
theorem signTop17hl_ok : signTop17hl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hll_ok, signTop17hlr_ok⟩

def signTop17hrll : Hull :=
  (.fork 303 (.fork 268 (.ray 18530286504020591007 570801438830 45248111987343)
    (.ray 18531736772109999877 528273834286 52680708057841))
    (.fork 335 (.ray 18533032471286631329 494352631091 60417113460824)
    (.ray 18534397819779964962 462609555887 46812076243931)))
theorem signTop17hrll_ok : signTop17hrll.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrl : Hull :=
  (.fork 411 (.ray 18535809023562656229 432904748026 36542772580096)
    (.ray 18537266921046799332 405107327505 33960507166607))
theorem signTop17hrlrl_ok : signTop17hrlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrr : Hull :=
  (.fork 506 (.ray 18538777924766569189 379094818308 32973494853487)
    (.fork 562 (.ray 18540345667463128958 354752608781 37527239079838)
    (.ray 18541981845429107312 331973446638 38754638038978)))
theorem signTop17hrlrr_ok : signTop17hrlrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlr := Hull.fork 455 signTop17hrlrl signTop17hrlrr
theorem signTop17hrlr_ok : signTop17hrlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrlrl_ok, signTop17hrlrr_ok⟩

def signTop17hrl := Hull.fork 371 signTop17hrll signTop17hrlr
theorem signTop17hrl_ok : signTop17hrl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrll_ok, signTop17hrlr_ok⟩

def signTop17hrrl : Hull :=
  (.fork 745 (.fork 681 (.ray 18543404001144880092 314112200626 31492261642615)
    (.ray 18544870719004201647 297211947465 26735529036595))
    (.fork 814 (.ray 18546384995637313630 281220982629 25826391605341)
    (.ray 18547950120643177949 266090383464 27840556578635)))
theorem signTop17hrrl_ok : signTop17hrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrrl : Hull :=
  (.fork 973 (.ray 18549570372256343503 251773859510 29730095886159)
    (.ray 18551251013544048084 238227610888 28489274330715))
theorem signTop17hrrrl_ok : signTop17hrrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrrr : Hull :=
  (.fork 1202 (.ray 18552994226144402950 225410194290 23550115675168)
    (.fork 1390 (.ray 18555908386282600609 206321214751 22541219309453)
    (.ray 18558999065212234082 188848795372 22216379742009)))
theorem signTop17hrrrr_ok : signTop17hrrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrr := Hull.fork 1063 signTop17hrrrl signTop17hrrrr
theorem signTop17hrrr_ok : signTop17hrrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrrl_ok, signTop17hrrrr_ok⟩

def signTop17hrr := Hull.fork 889 signTop17hrrl signTop17hrrr
theorem signTop17hrr_ok : signTop17hrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrl_ok, signTop17hrrr_ok⟩

def signTop17hr := Hull.fork 624 signTop17hrl signTop17hrr
theorem signTop17hr_ok : signTop17hr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrl_ok, signTop17hrr_ok⟩

def signTop17h := Hull.fork 240 signTop17hl signTop17hr
theorem signTop17h_ok : signTop17h.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hl_ok, signTop17hr_ok⟩

def signTop17face := curve 7 1 signTop17f signTop17h

def signTop17 := row signTop17face 1501
theorem signTop17cdf1 : segment (cdf 7 signTop17g) signTop17f 1 1 = true := by decide +kernel

def signTop18g := grid Nat.mul 18446798701602677395 1501 signTop16 signTop17

def signTop18f (_ : ℕ) := 18604748102564247805

def signTop18hllll : Hull :=
  (.fork 2 (.ray 18608183469886154548 17483008871121 863136731458145)
    (.ray 18610857822884947563 12271495968668 806585856304300))
theorem signTop18hllll_ok : signTop18hllll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrl : Hull :=
  (.ray 18614681597538504138 8240698149296 876122735539796)
theorem signTop18hlllrl_ok : signTop18hlllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrr : Hull :=
  (.fork 11 (.ray 18618838521317710033 5784227123807 937712117748023)
    (.ray 18623745984059207964 4150821767497 510528328824798))
theorem signTop18hlllrr_ok : signTop18hlllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllr := Hull.fork 7 signTop18hlllrl signTop18hlllrr
theorem signTop18hlllr_ok : signTop18hlllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlllrl_ok, signTop18hlllrr_ok⟩

def signTop18hlll := Hull.fork 4 signTop18hllll signTop18hlllr
theorem signTop18hlll_ok : signTop18hlll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllll_ok, signTop18hlllr_ok⟩

def signTop18hllrl : Hull :=
  (.fork 23 (.ray 18628059257319758606 3148048216281 261312772179782)
    (.ray 18632436307558793081 2414083978768 187398289693417))
theorem signTop18hllrl_ok : signTop18hllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrl : Hull :=
  (.ray 18637239559868582505 1851242756196 182508492279725)
theorem signTop18hllrrl_ok : signTop18hllrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrr : Hull :=
  (.fork 68 (.ray 18642159492388824586 1451382182573 204925341304619)
    (.ray 18646902687809018022 1176281665091 213131196219388))
theorem signTop18hllrrr_ok : signTop18hllrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrr := Hull.fork 49 signTop18hllrrl signTop18hllrrr
theorem signTop18hllrr_ok : signTop18hllrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrrl_ok, signTop18hllrrr_ok⟩

def signTop18hllr := Hull.fork 34 signTop18hllrl signTop18hllrr
theorem signTop18hllr_ok : signTop18hllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrl_ok, signTop18hllrr_ok⟩

def signTop18hll := Hull.fork 16 signTop18hlll signTop18hllr
theorem signTop18hll_ok : signTop18hll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlll_ok, signTop18hllr_ok⟩

def signTop18hlrll : Hull :=
  (.fork 125 (.ray 18651999559961062973 963927957026 99150378115798)
    (.ray 18657536720806328936 789910387887 99578127881823))
theorem signTop18hlrll_ok : signTop18hlrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrl : Hull :=
  (.ray 18663523419157844232 640187758602 83124000488112)
theorem signTop18hlrlrl_ok : signTop18hlrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrr : Hull :=
  (.fork 266 (.ray 18668903721267945534 536349686423 115441539037181)
    (.ray 18674873817972747974 449354087548 56880770160144))
theorem signTop18hlrlrr_ok : signTop18hlrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlr := Hull.fork 204 signTop18hlrlrl signTop18hlrlrr
theorem signTop18hlrlr_ok : signTop18hlrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrlrl_ok, signTop18hlrlrr_ok⟩

def signTop18hlrl := Hull.fork 156 signTop18hlrll signTop18hlrlr
theorem signTop18hlrl_ok : signTop18hlrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrll_ok, signTop18hlrlr_ok⟩

def signTop18hlrrl : Hull :=
  (.fork 436 (.ray 18680888790304497547 380656342633 55337952381192)
    (.ray 18686959768435549451 326047708978 70070043132462))
theorem signTop18hlrrl_ok : signTop18hlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrl : Hull :=
  (.ray 18693563726779456153 279273183247 48714782153467)
theorem signTop18hlrrrl_ok : signTop18hlrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrr : Hull :=
  (.fork 814 (.ray 18700172039634240392 241869455014 38668365315659)
    (.ray 18703917583262605093 223848952902 45487028653059))
theorem signTop18hlrrrr_ok : signTop18hlrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrr := Hull.fork 690 signTop18hlrrrl signTop18hlrrrr
theorem signTop18hlrrr_ok : signTop18hlrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrrl_ok, signTop18hlrrrr_ok⟩

def signTop18hlrr := Hull.fork 550 signTop18hlrrl signTop18hlrrr
theorem signTop18hlrr_ok : signTop18hlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrl_ok, signTop18hlrrr_ok⟩

def signTop18hlr := Hull.fork 342 signTop18hlrl signTop18hlrr
theorem signTop18hlr_ok : signTop18hlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrl_ok, signTop18hlrr_ok⟩

def signTop18hl := Hull.fork 92 signTop18hll signTop18hlr
theorem signTop18hl_ok : signTop18hl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hll_ok, signTop18hlr_ok⟩

def signTop18hrlll : Hull :=
  (.fork 1036 (.ray 18707866034620042506 207171069668 44518168920330)
    (.ray 18711968537870419685 191735773391 33470908026460))
theorem signTop18hrlll_ok : signTop18hrlll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrl : Hull :=
  (.ray 18716270434076175317 177450485035 33359538236315)
theorem signTop18hrllrl_ok : signTop18hrllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrr : Hull :=
  (.fork 1471 (.ray 18720088759159368431 166056140721 31705325557106)
    (.ray 18724738249131946148 153684115347 38675335685209))
theorem signTop18hrllrr_ok : signTop18hrllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllr := Hull.fork 1309 signTop18hrllrl signTop18hrllrr
theorem signTop18hrllr_ok : signTop18hrllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrllrl_ok, signTop18hrllrr_ok⟩

def signTop18hrll := Hull.fork 1177 signTop18hrlll signTop18hrllr
theorem signTop18hrll_ok : signTop18hrll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlll_ok, signTop18hrllr_ok⟩

def signTop18hrlrl : Hull :=
  (.fork 1827 (.ray 18728916474449794586 143815842935 34210519265460)
    (.ray 18733242988000825412 134581226124 25040837693949))
theorem signTop18hrlrl_ok : signTop18hrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrl : Hull :=
  (.ray 18737757724309163484 125939576999 26295928775883)
theorem signTop18hrlrrl_ok : signTop18hrlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrr : Hull :=
  (.fork 2481 (.ray 18741643605608355777 119163620096 30496669939001)
    (.ray 18746505368588436786 111511957060 27514979446986))
theorem signTop18hrlrrr_ok : signTop18hrlrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrr := Hull.fork 2243 signTop18hrlrrl signTop18hrlrrr
theorem signTop18hrlrr_ok : signTop18hrlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrrl_ok, signTop18hrlrrr_ok⟩

def signTop18hrlr := Hull.fork 2042 signTop18hrlrl signTop18hrlrr
theorem signTop18hrlr_ok : signTop18hrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrl_ok, signTop18hrlrr_ok⟩

def signTop18hrl := Hull.fork 1653 signTop18hrll signTop18hrlr
theorem signTop18hrl_ok : signTop18hrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrll_ok, signTop18hrlr_ok⟩

def signTop18hrrll : Hull :=
  (.fork 3017 (.ray 18750713765366583144 105512252811 23375678603262)
    (.ray 18755946155581281843 98737163198 22435382161074))
theorem signTop18hrrll_ok : signTop18hrrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrl : Hull :=
  (.ray 18760493407525387463 93424784210 23641257475663)
theorem signTop18hrrlrl_ok : signTop18hrrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrr : Hull :=
  (.fork 4011 (.ray 18765188872209226656 88398228408 20256864358015)
    (.ray 18770073410204890193 83642117578 18562318765561))
theorem signTop18hrrlrr_ok : signTop18hrrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlr := Hull.fork 3647 signTop18hrrlrl signTop18hrrlrr
theorem signTop18hrrlr_ok : signTop18hrrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrlrl_ok, signTop18hrrlrr_ok⟩

def signTop18hrrl := Hull.fork 3345 signTop18hrrll signTop18hrrlr
theorem signTop18hrrl_ok : signTop18hrrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrll_ok, signTop18hrrlr_ok⟩

def signTop18hrrrl : Hull :=
  (.fork 4787 (.ray 18775110075607949430 79141900907 21464985652816)
    (.ray 18779309276899942717 75716694094 19079600871108))
theorem signTop18hrrrl_ok : signTop18hrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrl : Hull :=
  (.ray 18784751145557391318 71642890860 17033876556997)
theorem signTop18hrrrrl_ok : signTop18hrrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrr : Hull :=
  (.fork 6821 (.ray 18793748153110045127 65575775386 20645076599775)
    (.ray 18803450454194211429 60022456742 14920133887886))
theorem signTop18hrrrrr_ok : signTop18hrrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrr := Hull.fork 5795 signTop18hrrrrl signTop18hrrrrr
theorem signTop18hrrrr_ok : signTop18hrrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrrl_ok, signTop18hrrrrr_ok⟩

def signTop18hrrr := Hull.fork 5217 signTop18hrrrl signTop18hrrrr
theorem signTop18hrrr_ok : signTop18hrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrl_ok, signTop18hrrrr_ok⟩

def signTop18hrr := Hull.fork 4375 signTop18hrrl signTop18hrrr
theorem signTop18hrr_ok : signTop18hrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrl_ok, signTop18hrrr_ok⟩

def signTop18hr := Hull.fork 2738 signTop18hrl signTop18hrr
theorem signTop18hr_ok : signTop18hr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrl_ok, signTop18hrr_ok⟩

def signTop18h := Hull.fork 925 signTop18hl signTop18hr
theorem signTop18h_ok : signTop18h.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hl_ok, signTop18hr_ok⟩

def signTop18face := curve 8 1 signTop18f signTop18h

def signTop18 := row signTop18face 7260
theorem signTop18cdf1 : segment (cdf 8 signTop18g) signTop18f 1 1 = true := by decide +kernel
theorem signTop18mono1 : segment signTop18face (later signTop18face) 2500 1 = true := by decide +kernel
theorem signTop18mono2501 : segment signTop18face (later signTop18face) 2500 2501 = true := by decide +kernel
theorem signTop18mono5001 : segment signTop18face (later signTop18face) 2259 5001 = true := by decide +kernel
theorem troot0 : sparseTest 18446798701602677395 14520 signTop8face signTop18face topStep (ur (2^19)) 1441 topLimit = true := by decide +kernel

theorem signTop8_major : Major 7260 signTop8 signTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop8mono2501 i (by omega) b
  · exact segment_ok signTop8mono5001 i (by omega) he

theorem signTop18_major : Major 7260 signTop18 signTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop18mono2501 i (by omega) b
  · exact segment_ok signTop18mono5001 i (by omega) he

theorem signTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18446798701602677395 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ topLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z signTop0 signTop0 signTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z signTop1 signTop1 signTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z signTop2 signTop2 signTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 signTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop3cdf33 i (by omega) h33
    exact segment_ok signTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z signTop3 signTop3 signTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 signTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop4cdf33 i (by omega) h33
    exact segment_ok signTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z signTop4 signTop4 signTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 signTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop5cdf97 i (by omega) h97
    exact segment_ok signTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z signTop5 signTop5 signTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 signTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop6cdf97 i (by omega) h97
    exact segment_ok signTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z signTop6 signTop6 signTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 signTop7h_ok ?_
    intro i hi he
    exact segment_ok signTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z signTop7 signTop7 signTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 signTop8h_ok ?_
    intro i hi he
    exact segment_ok signTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z signTop1 signTop1 signTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z signTop3 signTop9 signTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 signTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop10cdf33 i (by omega) h33
    exact segment_ok signTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z signTop4 signTop10 signTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 signTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop11cdf97 i (by omega) h97
    exact segment_ok signTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z signTop5 signTop11 signTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 signTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop12cdf97 i (by omega) h97
    exact segment_ok signTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z signTop9 signTop9 signTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 signTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop13cdf33 i (by omega) h33
    exact segment_ok signTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z signTop13 signTop13 signTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 signTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop14cdf97 i (by omega) h97
    exact segment_ok signTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z signTop14 signTop14 signTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 signTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop15cdf97 i (by omega) h97
    exact segment_ok signTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z signTop12 signTop15 signTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 signTop16h_ok ?_
    intro i hi he
    exact segment_ok signTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z signTop15 signTop15 signTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 signTop17h_ok ?_
    intro i hi he
    exact segment_ok signTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z signTop16 signTop17 signTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 signTop18h_ok ?_
    intro i hi he
    exact segment_ok signTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    signTop8_major signTop18_major troot0

/-! Top tree at the key generation rate. -/

def keyTop0 := t0

def keyTop1 := zeroRow 18447261662779191468 5 12 keyTop0 keyTop0

def keyTop2 := zeroRow 18447261662779191468 12 114 keyTop1 keyTop1

def keyTop3g := grid Nat.mul 18447261662779191468 114 keyTop2 keyTop2

def keyTop3f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170843405351434195 + x*(0 + x*(1213942082230816178379309966 + x*(0 + x*(199829794855081774623779432 + x*(0 + x*(4265481247555125191366173 + x*(0 + x*(13066652840193761702900 + x*(0 + x*(2862824238486902243))))))))))
  let v := 0 + x*(1183831539027192368225124222 + x*(0 + x*(595277137873766979013568878 + x*(0 + x*(33983649933007081799895426 + x*(0 + x*(298415327324926322908610 + x*(0 + x*(301698251366871285804)))))))))
  S + 3969760168547 + (a - v) / d

end
end Next60.Cost.Fraction
