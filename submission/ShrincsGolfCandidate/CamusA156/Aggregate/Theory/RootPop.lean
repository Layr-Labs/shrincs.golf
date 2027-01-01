import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option exponentiation.threshold 3000

noncomputable section
namespace AggregateRoot
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window
open AggregateMoment AggregateDual AggregateModel

/-- A nonnegative quartic in the *available* population, directly in counts. -/
structure Curve4 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat

noncomputable def Curve4.numer (p : Curve4) (x : Nat) : Nat :=
  Nat.add p.c0 (Nat.mul x (Nat.add p.c1 (Nat.mul x (Nat.add p.c2
    (Nat.mul x (Nat.add p.c3 (Nat.mul x p.c4)))))))

noncomputable def Curve4.real (p : Curve4) (x : Rat) : Rat :=
  amount (2^56) 1 * ((p.c0:Rat)+x*(p.c1+x*(p.c2+x*(p.c3+x*p.c4))))

noncomputable def Curve4.check (p : Curve4) (x value : Nat) := Nat.ble value (Nat.shiftLeft (p.numer x) 136)

theorem Curve4.pos (p : Curve4) {f : Rat → Rat} (h : Positive f) :
    Positive (fun x => p.real (f x)) := by
  have k (a : Nat) : Positive (fun _ => (a:Rat)) := .const _ Rat.natCast_nonneg
  exact (Positive.const _ (amt_nn 1 (Nat.two_pow_pos 56))).mul
    ((k p.c0).add (h.mul ((k p.c1).add (h.mul ((k p.c2).add
      (h.mul ((k p.c3).add (h.mul (k p.c4)))))))))

theorem Curve4.value (p : Curve4) (x : Nat) :
    p.real (x:Rat) = amount Q192 (Nat.shiftLeft (p.numer x) 136) := by
  have cast : ((p.numer x:Nat):Rat) =
      (p.c0:Rat)+(x:Rat)*(p.c1+(x:Rat)*(p.c2+(x:Rat)*(p.c3+(x:Rat)*p.c4))) := by
    change ((p.c0+x*(p.c1+x*(p.c2+x*(p.c3+x*p.c4))):Nat):Rat) = _
    simp only [Rat.natCast_add,Rat.natCast_mul]
  rw [Curve4.real,← cast,Rat.mul_comm,AggregateBasis.put_cast,Nat.mul_one,
    show Nat.shiftLeft (p.numer x) 136 = p.numer x * 2^136 from Nat.shiftLeft_eq _ _,
    show Q192 = 2^56*2^136 by decide +kernel,← amt_mul _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    amt_self (Nat.two_pow_pos _),Rat.mul_one]

theorem positive_mono {f : Rat → Rat} (hf : Positive f) {x y : Rat}
    (hx : 0 ≤ x) (h : x ≤ y) : f x ≤ f y := by
  induction hf with
  | const _ _ => exact Rat.le_refl
  | parameter => exact h
  | add _ _ a b => exact A156.RowsClosed.WindowSound1.rat_add_le_add_ws a b
  | mul f g a b =>
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (g.nn hx))
      (Rat.mul_le_mul_of_nonneg_left b (f.nn (Rat.le_trans hx h)))

theorem Curve4.covers {p : Curve4} {m v : Nat} (hc : p.check m v) {x : Rat} (hx : (m:Rat) ≤ x) :
    amount Q192 v ≤ p.real x := by
  have h := amount_mono (show 0 < Q192 from Nat.two_pow_pos 192) (Nat.le_of_ble_eq_true hc)
  rw [← Curve4.value] at h
  exact Rat.le_trans h (positive_mono (p.pos Positive.parameter) Rat.natCast_nonneg hx)

/-- Extend a single packed binomial polynomial without building the list
of intermediate distributions or any owner-by-load price table. -/
noncomputable def repeated (D a seed : Nat) : Nat → Nat
  | 0 => seed
  | k+1 => swarExtend D a (repeated D a seed k)

noncomputable def packedRates (D s m h : Nat) : Nat :=
  repeated D (hotRate s) (repeated D (coldRate s) 1 (m-h)) (min h m)

theorem packed_bound : 4096000 ^ 79 < 2 ^ PL := by decide +kernel

theorem repeated_eq {D a : Nat} (hd : D ≤ 4096000) (ha : a ≤ D)
    (rs : List Nat) (hok : ∀ r ∈ rs, r ≤ D) (n : Nat) (hs : n+rs.length ≤ 79) :
    repeated D a (polyVal PL ((weights D rs).take 15)) n =
      polyVal PL ((weights D (List.replicate n a ++ rs)).take 15) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let ks := List.replicate n a ++ rs
    have hu : ∀ v ∈ ks, v ≤ D := by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact (List.mem_replicate.mp hv).2.symm ▸ ha
      exact hok _ hv
    have hsum : invoice (fun _ => 1) 0 (weights D ks) * D < 2^PL := by
      rw [invoice_one D ks hu,← Nat.pow_succ]
      have hlen : ks.length = n+rs.length := by simp [ks]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left hd _)
        (Nat.pow_le_pow_right (by decide) (by omega : ks.length+1 ≤ 79))) packed_bound
    rw [repeated,ih (by omega),swarExtend_eq ha hsum,List.replicate_succ]
    rfl

theorem packedRates_eq {u s m : Nat} (hu : u ∈ owners) (hs : s ≤ 63) (hm : m ≤ 79) (h : Nat) :
    packedRates (rateDen u) s m h =
      polyVal PL ((weights (rateDen u) (rates s m h)).take 15) := by
  have hd : rateDen u ≤ 4096000 := by have := owner_upper hu; unfold rateDen; omega
  have hr := rate_ok (owner_lower hu) hs
  have hc := Nat.le_trans hr.1 hr.2
  have co := repeated_eq hd hc [] (by simp) (m-h) (by simp;omega)
  rw [List.append_nil] at co
  have cp : polyVal PL ((weights (rateDen u) []).take 15) = 1 := by rfl
  rw [cp] at co
  unfold packedRates
  rw [co]
  apply repeated_eq hd hr.2
  · intro r hmem
    exact (List.mem_replicate.mp hmem).2.symm ▸ hc
  simp only [List.length_replicate]
  omega

noncomputable def availableHot (m a : Nat) := if a = 10 then m else min m a

noncomputable def directComputed (u a m : Nat) (n : Nat) :=
  let h := availableHot m a
  computeDirectOneSwar u (Nat.pow (rateDen u) m) (packedRates (rateDen u) 63 m h)
    m h directCompRevTab n

noncomputable def missComputed (u d m : Nat) (n : Nat) :=
  let s := Excluded.nonWinCount d
  (computeMissVecSwar u (buildComb15Tab 10) (Nat.pow (rateDen u) m)
    (packedRates (rateDen u) s m m) m (missCompRevTab.get d)).get n

theorem directComputed_eq {u m n : Nat} (hu : u ∈ owners) (a : Nat)
    (hm : m ≤ 79) (hn : n < 6) :
    directComputed u a m n = direct u n m (availableHot m a) :=
  computeDirectOneSwar_eq hu hm hn rfl (packedRates_eq hu (Nat.le_refl _) hm _)
    (directCompRevTab_get hn)

theorem missComputed_eq {u d m n : Nat} (hu : u ∈ owners) (hd : d < 6)
    (hm : m ≤ 79) (hn : n ≤ 10) :
    missComputed u d m n = missing cellTable u m m d n := by
  refine computeMissVecSwar_get_gen hu hm hd hn rfl
    (packedRates_eq hu (nonWinCount_le_63 _) hm m) ?_ (fun k hk => missCompRevTab_get hd hk)
  intro k hk
  rw [buildComb15Tab_get (by decide) hn (by omega),if_pos hk]

end AggregateRoot
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 3000

noncomputable section
namespace AggregateRoot
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.RootCharge

noncomputable def basis16 : List Curve4 := [
  ⟨530031823329,449339309906,292671621017,0,0⟩,
  ⟨8882839501717,99365706933710,1408094422823,0,0⟩,
  ⟨2876408907588930,312101565428207,0,0,0⟩,
  ⟨10290230937489841,411996353367139,0,0,0⟩,
  ⟨494964130642,1343065036952,292553732784,0,0⟩,
  ⟨102141163988491,106811464823212,1253260193485,0,0⟩,
  ⟨2901696823976080,632377482958865,0,0,0⟩,
  ⟨10290230937489841,886067008012837,0,0,0⟩,
  ⟨1218663158484,2088230664869,292090477766,0,0⟩,
  ⟨205094862605890,113616532789706,1111148890496,0,0⟩,
  ⟨3313295928067392,437770611470165,0,0,0⟩,
  ⟨10290230937489841,886067008012837,0,0,0⟩,
  ⟨2651230714205,2710875755167,291217759800,0,0⟩,
  ⟨317001895016576,119827517719166,980781483281,0,0⟩,
  ⟨3721778592262368,372482384323167,0,0,0⟩,
  ⟨10664884245311040,736243731490800,0,0,0⟩,
  ⟨4695702971796,3350398955685,289596370023,0,0⟩,
  ⟨437168709760804,125487823202151,861250194829,0,0⟩,
  ⟨4126991738389984,339255276366614,0,0,0⟩,
  ⟨11178218520114880,626938995289478,0,0,0⟩,
  ⟨7390887212047,4003659843466,287337876770,0,0⟩,
  ⟨564947313812740,130637853002863,751713773442,0,0⟩,
  ⟨4528801317509089,318676537105496,0,0,0⟩,
  ⟨11682333700002592,558524194581002,0,0,0⟩,
  ⟨10769633073050,4667836389041,284540759458,0,0⟩,
  ⟨699732495442754,135315203850361,651393016711,0,0⟩,
  ⟨4927090803357184,304303148692606,0,0,0⟩,
  ⟨12177409034093856,510634248844912,0,0,0⟩,
  ⟨14633154754084,5385299697101,279495747788,0,0⟩,
  ⟨836581006561349,140423536087619,524819010979,0,0⟩,
  ⟨5321759791253504,293394424036950,0,0,0⟩,
  ⟨12663623978072960,474544393785739,0,0,0⟩,
  ⟨19409387204459,6068504584390,275766495480,0,0⟩,
  ⟨983496395808359,144220514750119,443597174088,0,0⟩,
  ⟨5712722695476160,286550781056165,0,0,0⟩,
  ⟨13141157780087104,445893991085481,0,0,0⟩,
  ⟨24937406232583,6755481853491,271748777434,0,0⟩,
  ⟨1135900960345092,147642460358544,369381616847,0,0⟩,
  ⟨6099907538579744,283340853585226,0,0,0⟩,
  ⟨13610189107990464,422261275137242,0,0,0⟩,
  ⟨0,2252226957521,1160447479221,0,95190615⟩,
  ⟨8882839501717,266747654840592,2585617802381,0,0⟩,
  ⟨3832439641626720,565680783769582,0,0,0⟩,
  ⟨11397347189756226,669548216005678,0,0,0⟩,
  ⟨72057594037927936,0,0,0,0⟩,
  ⟨30867437046861708,9494131863449,0,0,158916⟩,
  ⟨20469516688011044,9493533692835,0,0,199032⟩,
  ⟨30714610369031811,1494055676419060,0,0,0⟩,
  ⟨24072905441370432,244141734956719,0,0,0⟩,
  ⟨17872246925639105,98191096139523,0,0,0⟩,
  ⟨3839075205038786,1716341220084438,0,0,0⟩,
  ⟨16241687083867072,431197337789207,0,0,0⟩,
  ⟨14611028925741280,172043004213799,0,0,0⟩,
  ⟨0,684128673604126,10602339827131,0,0⟩,
  ⟨9503417182361280,471939089528726,0,0,0⟩,
  ⟨11327121821534624,210284882041948,0,0,0⟩,
  ⟨0,163960521319617,8441135544600,0,0⟩,
  ⟨4624736612581536,441790333789941,0,0,0⟩,
  ⟨8323444575830912,252375757556778,0,0,0⟩,
  ⟨0,34329193811161,3420444136051,0,0⟩,
  ⟨1601379166129648,343651155962431,0,0,0⟩,
  ⟨5730989862988160,304274631493344,0,0,0⟩]

noncomputable def basis32 : List Curve4 := [
  ⟨378924984494,319386920065,71815392742,23551681,0⟩,
  ⟨8882839501717,46559405010901,479216565109,0,0⟩,
  ⟨2876408907588930,164660731146032,0,0,0⟩,
  ⟨10290230937489841,206677541699627,0,0,0⟩,
  ⟨626765348235,489582647544,72520063530,13416836,0⟩,
  ⟨60537070808237,48561507655368,445785789847,0,0⟩,
  ⟨2876408907588930,328832699673008,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨1043127857013,680236622895,73159084989,3790867,0⟩,
  ⟨114242069944720,50290688878909,423334403077,0,0⟩,
  ⟨2876408907588930,328832699673008,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨1595736453887,888144400118,73429515544,0,0⟩,
  ⟨169923753411884,51950498097857,401771911654,0,0⟩,
  ⟨2876408907588930,328832699673008,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨2301256506194,1067385774390,73452809975,0,0⟩,
  ⟨227510283348104,53543285444121,381065108570,0,0⟩,
  ⟨3066057552639446,280151937873873,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨3196611444305,1229492996107,73475906971,0,0⟩,
  ⟨286932004412268,55071325475346,361181964482,0,0⟩,
  ⟨3268061190250599,248698122118495,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨4273605514194,1385955688639,73460524369,0,0⟩,
  ⟨348121382246087,56536819441657,342091589537,0,0⟩,
  ⟨3469378908041617,227614279103821,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨5550443473044,1537208035649,73481946603,0,0⟩,
  ⟨411012943487996,57941897495283,323764196193,0,0⟩,
  ⟨3669990026330724,212440724516656,0,0,0⟩,
  ⟨10395192283080392,410071210727271,0,0,0⟩,
  ⟨7009291944841,1688611424822,73451223970,0,0⟩,
  ⟨475543217310359,59288620843688,306171063014,0,0⟩,
  ⟨3869875050442471,200948925782738,0,0,0⟩,
  ⟨10653083818205858,376190487340534,0,0,0⟩,
  ⟨8646777827605,1841152139072,73376288428,0,0⟩,
  ⟨541650678451850,60578983846858,289284499467,0,0⟩,
  ⟨4069015625516707,191901892435938,0,0,0⟩,
  ⟨10908704143305732,349857898256128,0,0,0⟩,
  ⟨238172458092,563574497195,332736579303,0,0⟩,
  ⟨8882839501717,114190606693804,1382366275094,0,0⟩,
  ⟨2876408907588930,328832699673008,0,0,0⟩,
  ⟨10290230937489841,443033504006418,0,0,0⟩,
  ⟨72057594037927936,0,0,0,0⟩,
  ⟨30867409560018955,4748249850380,0,0,37⟩,
  ⟨20469482262507513,4748249629963,0,0,46⟩,
  ⟨14903843859362640,1345793197196995,0,0,0⟩,
  ⟨21814947829160824,206857236912382,0,0,0⟩,
  ⟨17050316497451958,79937665031929,0,0,0⟩,
  ⟨0,984829265773272,682624051442,0,0⟩,
  ⟨13733566379404124,315064410553161,0,0,0⟩,
  ⟨13539660643418480,126091724948695,0,0,0⟩,
  ⟨0,269742931893296,5558993939175,0,0⟩,
  ⟨7581801791915926,315620547031154,0,0,0⟩,
  ⟨10279244361694022,144274613208747,0,0,0⟩,
  ⟨0,61690146824472,2984392669400,0,0⟩,
  ⟨3434017052381023,284131107335638,0,0,0⟩,
  ⟨7396671918647908,185199878984094,0,0,0⟩,
  ⟨0,13737423906881,1028405702905,0,0⟩,
  ⟨1023896723429880,207113304233993,0,0,0⟩,
  ⟨5423966463432803,198209260027930,0,0,0⟩]

noncomputable def basis64 : List Curve4 := [
  ⟨137009670870,202197995478,17380672714,8515434,0⟩,
  ⟨8882839501717,23016740381814,130533991202,0,0⟩,
  ⟨2876408907588930,83685141883290,0,0,0⟩,
  ⟨10290230937489841,107066779117797,0,0,0⟩,
  ⟨302603262959,248080686035,17477425642,7761001,0⟩,
  ⟨35633289608034,23452915106893,127397162659,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨510800497713,310314156086,17570005229,7024570,0⟩,
  ⟨62863379980859,23880711610984,124321282011,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨761918934108,366377432209,17658504106,6305791,0⟩,
  ⟨90564639934901,24300266134190,121305228017,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨1056264110411,411278584456,17743013142,5604316,0⟩,
  ⟨118728723294800,24711712813147,118347899022,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨1394129804873,451858192723,17823621483,4919805,0⟩,
  ⟨147347406696979,25115183711340,115448212641,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨1775798291522,490390141461,17900416579,4251926,0⟩,
  ⟨176412587912395,25510808849065,112605105456,0,0⟩,
  ⟨2876408907588930,164416349836504,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨2201540591178,527843745430,17973484209,3600350,0⟩,
  ⟨205916284190029,25898716233019,109817532706,0,0⟩,
  ⟨2911549861946742,158741690837393,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨2671616717720,564699274217,18042908521,2964755,0⟩,
  ⟨235850630620884,26279031885529,107084467992,0,0⟩,
  ⟨3012216963603952,146652584310756,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨3186275919739,601219788089,18108772048,2344825,0⟩,
  ⟨266207878522462,26651879873401,104404902981,0,0⟩,
  ⟨3112723347793457,137231872959992,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨490945177674,310482947557,83960339692,0,0⟩,
  ⟨8882839501717,54763330897685,420839271566,0,0⟩,
  ⟨2876408907588930,169182224598207,0,0,0⟩,
  ⟨10290230937489841,221516752003209,0,0,0⟩,
  ⟨72057594037927936,0,0,0,0⟩,
  ⟨51462501793112644,1187062680884,0,0,0⟩,
  ⟨38565473845578714,1780594021323,0,0,0⟩,
  ⟨9549236524019424,822873849674733,0,0,0⟩,
  ⟨15312189882040442,471302569551338,0,0,0⟩,
  ⟨17120855960121306,278146773802294,0,0,0⟩,
  ⟨0,473728479539777,744928802477,0,0⟩,
  ⟨6164941978250924,349679255708914,0,0,0⟩,
  ⟨9629217769734876,236578565918710,0,0,0⟩,
  ⟨0,127110282214430,1668507955665,0,0⟩,
  ⟨3317059722350332,172072393139876,354722365370,0,0⟩,
  ⟨5681771217586644,165982638504697,0,0,0⟩,
  ⟨0,29309596368682,818094262720,0,0⟩,
  ⟨1622021604352905,95218591056005,158523251030,0,0⟩,
  ⟨3441853646483691,114147250361225,0,0,0⟩,
  ⟨0,6797308298154,268749720953,0,0⟩,
  ⟨511948361714940,55901257375909,56334101640,0,0⟩,
  ⟨1867939977573141,78261731580685,0,0,0⟩]

noncomputable def basis (u : Nat) := if u = 16 then basis16 else if u = 32 then basis32 else basis64

noncomputable def curve (u i : Nat) : Curve4 := (basis u)[i]?.getD ⟨0,0,0,0,0⟩

noncomputable def directBasis (u a n : Nat) := curve u (4*a+n)
noncomputable def missBasis (u d n : Nat) := curve u (44+3*d+n)

noncomputable def checkDirect (u : Nat) := (List.range 11).all fun a => (List.range 80).all fun m =>
  (List.range 4).all fun n => (directBasis u a n).check m (directComputed u a m n)

noncomputable def checkMissing (u : Nat) := (List.range 6).all fun d => (List.range 80).all fun m =>
  (List.range 3).all fun n => (missBasis u d n).check m (missComputed u d m n)

theorem checkD16 : checkDirect 16 := by decide +kernel
theorem checkD32 : checkDirect 32 := by decide +kernel
theorem checkD64 : checkDirect 64 := by decide +kernel

theorem checkM16 : checkMissing 16 := by decide +kernel
theorem checkM32 : checkMissing 32 := by decide +kernel
theorem checkM64 : checkMissing 64 := by decide +kernel

end AggregateRoot
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateRoot
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window
open AggregateMoment AggregateDual AggregateModel AggregateRates

theorem checkD {u : Nat} (hu : u ∈ owners) : checkDirect u := by
  unfold owners at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact checkD16
  · exact checkD32
  exact checkD64

theorem checkM {u : Nat} (hu : u ∈ owners) : checkMissing u := by
  unfold owners at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact checkM16
  · exact checkM32
  exact checkM64

theorem alias_cap {n : Nat} (hn : n ≤ 10) (f : Nat → Nat) (hf : ∀ k, f k ≤ Q192) :
    aliasNum n f ≤ Q192 * 2^n := by
  have h : (List.range 11).all (fun i =>
      Nat.beq (collect (List.range (i+1)) (combinations i)) (2^i)) := by decide +kernel
  have hv := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  unfold aliasNum
  refine Nat.le_trans (Word.mono (g:=fun k => combinations n k * Q192)
    (fun k _ => Nat.mul_le_mul_left _ (hf k))) ?_
  rw [Word.post,hv,Nat.mul_comm] <;> exact Nat.le_refl _

theorem missing_cap (u d n m : Nat) : missing cellTable u m m d n ≤ Q192 := by
  unfold missing
  split
  · exact Nat.le_refl _
  next hn =>
    split
    · apply (divCeil_le_iff (Nat.two_pow_pos _)).mpr
      exact alias_cap (by omega) _ (fun _ => Nat.min_le_left _ _)
    exact Nat.min_le_left _ _

noncomputable def directPrice (u a n : Nat) (x : Rat) := if n < 4 then (directBasis u a n).real x else 1
noncomputable def missPrice (u d n : Nat) (x : Rat) := if n < 3 then (missBasis u d n).real x else 1

theorem directPrice_pos (u a n : Nat) {f : Rat → Rat} (hf : Positive f) :
    Positive (fun z => directPrice u a n (f z)) := by
  unfold directPrice
  split
  · exact Curve4.pos _ hf
  exact .const _ (by decide)

theorem missPrice_pos (u d n : Nat) {f : Rat → Rat} (hf : Positive f) :
    Positive (fun z => missPrice u d n (f z)) := by
  unfold missPrice
  split
  · exact Curve4.pos _ hf
  exact .const _ (by decide)

theorem cost_cap {v : Nat} (h : v ≤ Q192) : amount Q192 v ≤ 1 := by
  have hp : 0 < Q192 := Nat.two_pow_pos _
  exact Rat.le_trans (amount_mono hp h) (by rw [amt_self hp] <;> exact Rat.le_refl)

theorem directPrice_le {u a m : Nat} (hu : u ∈ owners) (ha : a < 11) (hm : m ≤ 79)
    (n : Nat) {x : Rat} (hx : (m:Rat) ≤ x) :
    amount Q192 (direct u n m (availableHot m a)) ≤ directPrice u a n x := by
  unfold directPrice
  split
  next hn =>
    have h := checkD hu
    unfold checkDirect at h
    simp only [List.all_eq_true,List.mem_range] at h
    rw [← directComputed_eq hu a hm (show n < 6 by omega)]
    exact Curve4.covers (h a ha m (by omega) n hn) hx
  exact cost_cap (Nat.min_le_left _ _)

theorem missPrice_le {u m d : Nat} (hu : u ∈ owners) (hd : d < 6) (hm : m ≤ 79)
    (n : Nat) {x : Rat} (hx : (m:Rat) ≤ x) :
    amount Q192 (missing cellTable u m m d n) ≤ missPrice u d n x := by
  unfold missPrice
  split
  next hn =>
    have h := checkM hu
    unfold checkMissing at h
    simp only [List.all_eq_true,List.mem_range] at h
    rw [← missComputed_eq hu hd hm (show n ≤ 10 by omega)]
    exact Curve4.covers (h d hd m (by omega) n hn) hx
  exact cost_cap (missing_cap ..)

noncomputable def tagHot (t : Tag) := if t.length < 4 then 10 else costly t 1

theorem costly_cap {t : Tag} (ht : t ∈ tags) : costly t 1 ≤ 9 := by
  have h : tags.all (fun a => Nat.ble (costly a 1) 9) := by decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h t ht)

theorem tagHot_lt {t : Tag} (ht : t ∈ tags) : tagHot t < 11 := by
  unfold tagHot
  have := costly_cap ht
  split <;> omega

theorem tagHot_eq {q m : Nat} {t : Tag} (ht : t ∈ tags) (hm : m ≤ q) :
    min (cold q t true) m = availableHot m (tagHot t) := by
  have := costly_cap ht
  unfold availableHot tagHot cold
  split
  · rw [if_pos rfl]; omega
  rw [if_pos rfl,if_neg (show costly t 1 ≠ 10 by omega)]
  omega

noncomputable def pop (b : Band) (t : Tag) (n : Nat) := available b (n+t.headD 0)

theorem pop_le (b : Band) (q : Nat) (t : Tag) (n : Nat) :
    ((max 5 q-n-(Start.mk n t).excluded (max 5 q):Nat):Rat) ≤ pop b t n (b.atPoint q) := by
  unfold pop Start.excluded
  change ((max 5 q-n-min (max 5 q-n) (t.headD 0):Nat):Rat) ≤ _
  rw [show max 5 q-n-min (max 5 q-n) (t.headD 0) = max 5 q-(n+t.headD 0) by omega]
  exact available_le ..

end AggregateRoot
end

end ShrincsGolfCandidate.M_fb8cd8213a763849
