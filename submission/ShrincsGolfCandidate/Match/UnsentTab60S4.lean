import ShrincsGolfCandidate.Match.UnsentTab60S3

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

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


end
end Next60.Cost.Fraction
