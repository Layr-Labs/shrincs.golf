import ShrincsGolfCandidate.Match.UnsentTab60K3

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def keyTop16g := grid Nat.mul 18447261662779191468 546 keyTop12 keyTop15

def keyTop16f (_ : ℕ) := 19118585602327382361

def keyTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 19136063584948021888 196939805164725 5744846320582672)
    (.ray 19149031571580709661 141326060105724 5973844981103494))
    (.fork 6 (.ray 19169984089271750950 93860970616775 6217219109378503)
    (.ray 19185284309522608175 72777938169917 6625247215935690)))
theorem keyTop16hlll_ok : keyTop16hlll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrl : Hull :=
  (.fork 13 (.ray 19210875004322547724 52807086131051 2816223080838986)
    (.ray 19230870241722933843 40945569006211 1750931440659429))
theorem keyTop16hllrl_ok : keyTop16hllrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrr : Hull :=
  (.fork 25 (.ray 19250369902392792466 32458543969035 1401370869190737)
    (.fork 33 (.ray 19270509207517138503 26016859176096 1446934726470648)
    (.ray 19287977934332978595 21796940152808 1660139291602461)))
theorem keyTop16hllrr_ok : keyTop16hllrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllr := Hull.fork 18 keyTop16hllrl keyTop16hllrr
theorem keyTop16hllr_ok : keyTop16hllr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hllrl_ok, keyTop16hllrr_ok⟩

def keyTop16hll := Hull.fork 9 keyTop16hlll keyTop16hllr
theorem keyTop16hll_ok : keyTop16hll.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlll_ok, keyTop16hllr_ok⟩

def keyTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 19306921020388948943 18261489475318 1888428834401879)
    (.ray 19328435141209165283 15299486786643 972755576021948))
    (.fork 88 (.ray 19349442383034210294 12960484494857 685317971639727)
    (.ray 19370255467623896647 11101184463578 722705622532985)))
theorem keyTop16hlrl_ok : keyTop16hlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrl : Hull :=
  (.fork 141 (.ray 19391131989339669270 9614376163872 881992368964922)
    (.ray 19411302122970375635 8512954604784 578855186741860))
theorem keyTop16hlrrl_ok : keyTop16hlrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrr : Hull :=
  (.fork 193 (.ray 19423420927581260061 7966325859986 691164010815516)
    (.fork 210 (.ray 19451697384666198970 6823483559104 617404481883932)
    (.ray 19465474159948159127 6315099398394 483035276657448)))
theorem keyTop16hlrrr_ok : keyTop16hlrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrr := Hull.fork 175 keyTop16hlrrl keyTop16hlrrr
theorem keyTop16hlrr_ok : keyTop16hlrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrrl_ok, keyTop16hlrrr_ok⟩

def keyTop16hlr := Hull.fork 111 keyTop16hlrl keyTop16hlrr
theorem keyTop16hlr_ok : keyTop16hlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrl_ok, keyTop16hlrr_ok⟩

def keyTop16hl := Hull.fork 43 keyTop16hll keyTop16hlr
theorem keyTop16hl_ok : keyTop16hl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hll_ok, keyTop16hlr_ok⟩

def keyTop16hrll : Hull :=
  (.fork 297 (.fork 268 (.ray 19477869423546332260 5909598016362 465017981107363)
    (.ray 19490708182976150005 5530134446319 526526319420341))
    (.fork 329 (.ray 19504058309853340266 5175036763869 585949437682130)
    (.ray 19518058224732661915 4842740401226 506695462995923)))
theorem keyTop16hrll_ok : keyTop16hrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrl : Hull :=
  (.fork 403 (.ray 19532594263531143613 4531781253691 391034338905009)
    (.ray 19547582325573466370 4240789228782 361055329892656))
theorem keyTop16hrlrl_ok : keyTop16hrlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrr : Hull :=
  (.fork 487 (.ray 19560515491212207593 4012621041025 337016941995490)
    (.fork 532 (.ray 19573817869955832267 3796729040340 375819440139885)
    (.ray 19587577843579058232 3592452728125 416556310603895)))
theorem keyTop16hrlrr_ok : keyTop16hrlrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlr := Hull.fork 446 keyTop16hrlrl keyTop16hrlrr
theorem keyTop16hrlr_ok : keyTop16hrlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrlrl_ok, keyTop16hrlrr_ok⟩

def keyTop16hrl := Hull.fork 364 keyTop16hrll keyTop16hrlr
theorem keyTop16hrl_ok : keyTop16hrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrll_ok, keyTop16hrlr_ok⟩

def keyTop16hrrll : Hull :=
  (.fork 634 (.ray 19601885012415349168 3399167142740 388081448199735)
    (.ray 19616713682997985977 3216280947506 316511007188594))
theorem keyTop16hrrll_ok : keyTop16hrrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrlr : Hull :=
  (.fork 758 (.ray 19632028085897115605 3043234621570 269630443832215)
    (.fork 829 (.ray 19647834922821893983 2879498748113 271808948227044)
    (.ray 19664184934735767339 2724572394653 307946025899771)))
theorem keyTop16hrrlr_ok : keyTop16hrrlr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrl := Hull.fork 693 keyTop16hrrll keyTop16hrrlr
theorem keyTop16hrrl_ok : keyTop16hrrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrll_ok, keyTop16hrrlr_ok⟩

def keyTop16hrrrl : Hull :=
  (.fork 993 (.ray 19681127022025375570 2577981580500 347921061567569)
    (.ray 19698796577924368123 2439277826656 271329188972294))
theorem keyTop16hrrrl_ok : keyTop16hrrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrrr : Hull :=
  (.fork 1229 (.ray 19717073342268116586 2308036783747 228623067794867)
    (.fork 1424 (.ray 19747656979521205510 2112579488307 266977825905661)
    (.ray 19780279183692018342 1933674595588 230113682806255)))
theorem keyTop16hrrrr_ok : keyTop16hrrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrr := Hull.fork 1086 keyTop16hrrrl keyTop16hrrrr
theorem keyTop16hrrr_ok : keyTop16hrrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrrl_ok, keyTop16hrrrr_ok⟩

def keyTop16hrr := Hull.fork 907 keyTop16hrrl keyTop16hrrr
theorem keyTop16hrr_ok : keyTop16hrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrl_ok, keyTop16hrrr_ok⟩

def keyTop16hr := Hull.fork 581 keyTop16hrl keyTop16hrr
theorem keyTop16hr_ok : keyTop16hr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrl_ok, keyTop16hrr_ok⟩

def keyTop16h := Hull.fork 240 keyTop16hl keyTop16hr
theorem keyTop16h_ok : keyTop16h.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hl_ok, keyTop16hr_ok⟩

def keyTop16face := curve 7 1 keyTop16f keyTop16h

def keyTop16 := row keyTop16face 1501
theorem keyTop16cdf1 : segment (cdf 7 keyTop16g) keyTop16f 1 1 = true := by decide +kernel

def keyTop17g := grid Nat.mul 18447261662779191468 546 keyTop15 keyTop15

def keyTop17f (_ : ℕ) := 18922007367954012303

def keyTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18937270582589382206 180050127610006 5307845359742668)
    (.ray 18949275764344178475 129205851175549 5388961623627789))
    (.fork 6 (.ray 18968340172302537884 85811396649926 5798425708931884)
    (.ray 18982437067026800446 66536457897511 6221445416020722)))
theorem keyTop17hlll_ok : keyTop17hlll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrl : Hull :=
  (.fork 13 (.ray 19005575770343393223 48815286435177 2488158979455702)
    (.ray 19024911378939110330 37434052087470 1484875995894968))
theorem keyTop17hllrl_ok : keyTop17hllrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrr : Hull :=
  (.fork 25 (.ray 19041194580896875634 30338659003288 1326326358439206)
    (.fork 34 (.ray 19059959170734350977 24317684109094 1356310240049826)
    (.ray 19078461757279038941 19927621298997 1568284718298198)))
theorem keyTop17hllrr_ok : keyTop17hllrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllr := Hull.fork 18 keyTop17hllrl keyTop17hllrr
theorem keyTop17hllr_ok : keyTop17hllr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hllrl_ok, keyTop17hllrr_ok⟩

def keyTop17hll := Hull.fork 9 keyTop17hlll keyTop17hllr
theorem keyTop17hll_ok : keyTop17hll.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlll_ok, keyTop17hllr_ok⟩

def keyTop17hlrl : Hull :=
  (.fork 74 (.fork 58 (.ray 19097917761912690351 16511723920137 1514360100403568)
    (.ray 19118270998145449617 13833532159700 856930895196669))
    (.fork 95 (.ray 19138411664636112807 11718646616397 670390994065986)
    (.ray 19158592893972614580 10037499586048 711950511600875)))
theorem keyTop17hlrl_ok : keyTop17hlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrl : Hull :=
  (.fork 150 (.ray 19177343378016203580 8789841412445 959312119157586)
    (.ray 19189982457682011753 8134953610557 547594755981232))
theorem keyTop17hlrrl_ok : keyTop17hlrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrr : Hull :=
  (.fork 191 (.ray 19199471028556209279 7697266773822 677837654421287)
    (.fork 204 (.ray 19222849337707412721 6740498833516 603207073709409)
    (.ray 19237787882521385763 6169676184071 494317912344448)))
theorem keyTop17hlrrr_ok : keyTop17hlrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrr := Hull.fork 173 keyTop17hlrrl keyTop17hlrrr
theorem keyTop17hlrr_ok : keyTop17hlrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrrl_ok, keyTop17hlrrr_ok⟩

def keyTop17hlr := Hull.fork 120 keyTop17hlrl keyTop17hlrr
theorem keyTop17hlr_ok : keyTop17hlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrl_ok, keyTop17hlrr_ok⟩

def keyTop17hl := Hull.fork 45 keyTop17hll keyTop17hlr
theorem keyTop17hl_ok : keyTop17hl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hll_ok, keyTop17hlr_ok⟩

def keyTop17hrll : Hull :=
  (.fork 294 (.fork 261 (.ray 19249490105026009367 5773512630419 447716799563573)
    (.ray 19263754526937262809 5343356633479 508381967236680))
    (.fork 327 (.ray 19276498888189530306 5000252216133 592031621759398)
    (.ray 19289935789475399298 4679179014234 493417507673138)))
theorem keyTop17hrll_ok : keyTop17hrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrl : Hull :=
  (.fork 401 (.ray 19303880055953481476 4378722372565 389930294822502)
    (.ray 19318316772348491345 4097558472902 325548267396161))
theorem keyTop17hrlrl_ok : keyTop17hrlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrr : Hull :=
  (.fork 495 (.ray 19333279869059296198 3834448501245 329598077072014)
    (.fork 542 (.ray 19346189174994128518 3628142759937 366778927526491)
    (.ray 19359540314057215813 3432936935314 432459286280850)))
theorem keyTop17hrlrr_ok : keyTop17hrlrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlr := Hull.fork 445 keyTop17hrlrl keyTop17hrlrr
theorem keyTop17hrlr_ok : keyTop17hrlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrlrl_ok, keyTop17hrlrr_ok⟩

def keyTop17hrl := Hull.fork 362 keyTop17hrll keyTop17hrlr
theorem keyTop17hrl_ok : keyTop17hrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrll_ok, keyTop17hrlr_ok⟩

def keyTop17hrrll : Hull :=
  (.fork 647 (.ray 19373515204681839552 3248233815928 354237600994740)
    (.ray 19387954403756114850 3073468322241 294266452346624))
theorem keyTop17hrrll_ok : keyTop17hrrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrlr : Hull :=
  (.fork 775 (.ray 19402878267953101856 2908105777822 271127899949481)
    (.fork 848 (.ray 19418332623138115065 2751640273565 269402388157766)
    (.ray 19434331539410964072 2603593119909 294828035732938)))
theorem keyTop17hrrlr_ok : keyTop17hrrlr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrl := Hull.fork 708 keyTop17hrrll keyTop17hrrlr
theorem keyTop17hrrl_ok : keyTop17hrrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrll_ok, keyTop17hrrlr_ok⟩

def keyTop17hrrrl : Hull :=
  (.fork 1019 (.ray 19450934753846649851 2463511382341 323162007825517)
    (.ray 19468267694345688938 2330966495693 232809479323811))
theorem keyTop17hrrrl_ok : keyTop17hrrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrrr : Hull :=
  (.fork 1265 (.ray 19486170956266219038 2205552952989 224704939630057)
    (.fork 1468 (.ray 19516270005359038285 2018774554058 245483100737295)
    (.ray 19548396205647704077 1847813580984 207241550996535)))
theorem keyTop17hrrrr_ok : keyTop17hrrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrr := Hull.fork 1116 keyTop17hrrrl keyTop17hrrrr
theorem keyTop17hrrr_ok : keyTop17hrrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrrl_ok, keyTop17hrrrr_ok⟩

def keyTop17hrr := Hull.fork 930 keyTop17hrrl keyTop17hrrr
theorem keyTop17hrr_ok : keyTop17hrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrl_ok, keyTop17hrrr_ok⟩

def keyTop17hr := Hull.fork 592 keyTop17hrl keyTop17hrr
theorem keyTop17hr_ok : keyTop17hr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrl_ok, keyTop17hrr_ok⟩

def keyTop17h := Hull.fork 231 keyTop17hl keyTop17hr
theorem keyTop17h_ok : keyTop17h.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hl_ok, keyTop17hr_ok⟩

def keyTop17face := curve 7 1 keyTop17f keyTop17h

def keyTop17 := row keyTop17face 1501
theorem keyTop17cdf1 : segment (cdf 7 keyTop17g) keyTop17f 1 1 = true := by decide +kernel


end
end Next60.Cost.Fraction
