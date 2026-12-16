-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighPack

/-! First moments at the upper endpoints. Separate the shared middle
layers from the route-specific heads. All proposed entries are checked
against the packed recurrence before use. -/
namespace Pair54.Row.Live.High.Cache.Slice
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Initial values for the proposal only. -/
def seedAt (i : Nat) :=
  if i < 8 then
    [0, 226274916843466047065453139684717725172532428478642013122,
      8734223147059859456178763097729506155006728879028065072496,
      21165453642788374614038658266185579476450067883181675089246,
      31986210033486684373167790151133292399231708900319191683146,
      40938480732458152205883094492881537083023714018149725053655,
      48280645175415562973008536981393308625676230873937280049300,
      54305163939521089182173857143879565261066905219768946794559].getD i 0 <<< 52
  else if i ≤ 28 then Window.coeff1.getD i 0 <<< 152 else 2^248

/-- Compute a candidate triangle. Each entry is one vector of low
counts, with the same radix and directed rounding as Pack. -/
def suggest (q depth : Nat) : Rows := Id.run do
  let ones := (Array.range (q+1)).map fun n => (2^(448*(n+1))-1)/(2^448-1)
  let mask := 2^256-1
  let round (s n z : Nat) := ((z+(2^s-1)*ones[n]!) >>> s) &&& (mask*ones[n]!)
  let rate := propose 4 1
  let mut v := (Array.range (q+1)).map fun m =>
    (Array.range (m+1)).map fun a => seedAt a * ones[q-m]!
  for _ in [:depth] do
    let mut back := #[]
    for i in [:q+1] do
      let mut low := (Array.range (q-i+1)).map fun b => (v[i+b]!)[i]!
      let mut col := Array.replicate (q-i+1) 0
      for h in [:q-i+1] do
        let mut x := low[0]!
        for o in [:q-i-h+1] do
          col := col.modify (h+o) (· + ((x &&& mask) <<< (448*h)))
          x := round 3 (q-i-h-o-1) (7*x+(x >>> 448))
        for b in [:q-i-h] do
          low := low.set! b (round 3 (q-i-h-b-1) (7*low[b]!+low[b+1]!))
      back := back.push col
    for m in [:q+1] do
      let n := q-m
      let mut f := (Array.range (m+1)).map fun i => (back[i]!)[n]!
      if m > 12 then
        for d in [:m] do
          for i in [:m-d] do
            f := f.set! i (round 3 n (7*f[i]!+f[i+1]!))
        v := v.set! m (Array.replicate (m+1) f[0]!)
      else
        let mut row := #[]
        for a in [:m+1] do
          let cs := (rate[m]!)[a]!
          let mut x := 0
          for i in [:m+1] do
            x := x + ((cs >>> (177*i)) % 2^177)*f[i]!
          row := row.push (if a == 0 && m < 8 then 0 else round 176 n x)
        v := v.set! m row
  return v.toList.mapIdx fun m xs => if m > 12 then [xs[0]!] else xs.toList

elab "midState " id:ident q:num d:num : command =>
  Split.proofTable id.getId (suggest q.getNat d.getNat)

noncomputable section

def readAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 12) a 0)

def same (q : ℕ) (u v : V) :=
  scan (q+1) fun m => scan (m+1) fun a => force (m-a) fun b => Nat.beq (u a b) (v a b)

def front (q U : ℕ) (z : Bool) (tab : Rows) :=
  Pack.step q 0 start1 (Pack.step q 1 (grid U 1 z) (readAt tab))
def quoteAt (q U : ℕ) (tab : Rows) :=
  if U = 16 then
    Up.ceilQ (3*launch q (weights 16) (front q 16 true tab) +
      5*launch q (weights 16) (front q 16 false tab)) 8
  else launch q (weights U) (front q 64 false tab)

variable {q d i U n : ℕ} {u v : V} {tab : Rows}

theorem transfer {L : ℕ} {f : Up.Table} (h : same q u v = true)
    (base : FitsAt q L u f) : FitsAt q L v f := by
  intro a b j bound
  unfold same at h
  have row := scanned h (show a+b < q+1 by omega)
  have eq := scanned (m := a+b+1) row (show a < a+b+1 by omega)
  simp only [Radix.force_eq,Nat.add_sub_cancel_left,Nat.beq_eq] at eq
  rw [← eq]
  exact base a b j bound

def Middle (q d : ℕ) (tab : Rows) :=
  FitsAt q (lim d) (readAt tab) (suffixTable q 1 d)

theorem initial (le : d ≤ 12) (h : same q (layers q 1 d) (readAt tab) = true) :
    Middle q d tab := transfer h (layers_ok (.inl rfl) le)

def run (q : ℕ) (u : V) (n : ℕ) :=
  Nat.rec (motive := fun _ => V) u (fun _ x => Pack.step q 2 mid1 x) n

theorem resume (base : Middle q d tab) (hl : d+n ≤ 12) :
    FitsAt q (lim (d+n)) (run q (readAt tab) n) (suffixTable q 1 (d+n)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    exact step_ok (by decide : (2 : Fin 15).val ≤ 2) bound_mid1
      (show d+n < 14 by omega) (ih (by omega))

theorem nextState {out : Rows} (base : Middle q d tab) (hl : d+n ≤ 12)
    (h : same q (run q (readAt tab) n) (readAt out) = true) :
    Middle q (d+n) out := transfer h (resume base hl)

theorem front_ok (h : Middle q 12 tab) (U : ℕ) (z : Bool) :
    FitsAt q (lim 14) (front q U z tab) (top U q 1 z) := by
  have bd : bounded 1 (grid U 1 z) = true := by
    unfold grid
    split
    · cases z
      exacts [bound_raw1,bound_syn1]
    · exact bound_broad1
  exact step_ok (by decide : (0 : Fin 15).val ≤ 2) bound_start1 (by decide : 13 < 14)
    (step_ok (by decide : (1 : Fin 15).val ≤ 2) bd (by decide : 12 < 14) h)

theorem launch_ok (h : Middle q 12 tab) (U : ℕ) (z : Bool) :
    launch q (weights U) (front q U z tab) = price U q 1 z := by
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  exact (start_ok (front_ok h U z) _ hw (show 0+0+0+q ≤ q by omega)).read

theorem quote_eq (h : Middle q 12 tab) (U : ℕ) : quoteAt q U tab = Pack.cost U q 1 := by
  rw [cost_eq (.inl rfl),← fee_eq (.inl rfl),quoteAt,fee]
  split
  · rw [launch_ok h,launch_ok h]
  next ne =>
    have eq : front q 64 false tab = front q U false tab := by
      simp only [front,grid,if_neg ne,if_neg (show (64:ℕ) ≠ 16 by decide)]
    rw [eq,launch_ok h]

theorem fit (h : Middle q 12 tab) (check : quoteAt q U tab ≤ n * 2^48) :
    Fits U q 1 (Loss.units 200 n) :=
  high_fit (by rw [← quote_eq h]; exact check)

/-- The caller checks this short prefix against the full pricing table. -/
def charges : List (List ℕ) := [[1543490365185086141099023439421,
    2252408923472479743270917865199,
    3260107990974024639647321182563,
    4682077063921521915641761781236,
    6674718053528411444880388137991,
    9448616139660598868635827354638,
    13285748008588306953019359126076,
    18561694680448800682463373163398,
    25774190025138164552119098610290,
    35579659402942406270908872877116],
    [339033865945692224253374091387,
    493538426529398679172546901602,
    712777261537808883219488113232,
    1021679439832224336658519362344,
    1453993870620559095938783799321,
    2055154298530927083692421270119,
    2885998076439392231694101817524,
    4027571900871867974797113249639,
    5587315999092662002684358021676,
    7706989890388704523241377652008],
    [112061190423923161463311084697,
    163633970061644303759418312896,
    237062244180655562190559110050,
    340873520446871278642645351229,
    486657824902782754524370686351,
    690079591538519931864969468568,
    972196962918893895431530891840,
    1361174305677059352021574056510,
    1894495728489322558036774660305,
    2621814538885003137612359679745]]

def numerator (k q : ℕ) := (charges.getD k []).getD (q-29) 0

def Paid (q U i : ℕ) (tab : Rows) := quoteAt q U tab ≤ numerator i q * 2^48
instance paidDecidable (q U i : ℕ) (tab : Rows) : Decidable (Paid q U i tab) := by unfold Paid; infer_instance

def RowFits (q : ℕ) :=
  ∀ i < 3, Fits (owners i) q 1 (Loss.units 200 (numerator i q))

theorem row (h : Middle q 12 tab) (a : Paid q 16 0 tab)
    (b : Paid q 32 1 tab) (c : Paid q 64 2 tab) : RowFits q := by
  intro i hi
  interval_cases i
  exacts [fit h a,fit h b,fit h c]

/- Store one vector per group above the cutoff. The check still
visits every possible owner count, including zero. -/

midState first38 38 6
theorem half38 : Middle 38 6 first38 :=
  initial (by decide) (by decide +kernel)
midState m38 38 12
theorem mid38 : Middle 38 12 m38 :=
  nextState (n := 6) half38 (by decide) (by decide +kernel)
theorem synth38 : launch 38 (weights 16) (front 38 16 true m38) =
    10049107679436220653795424494585823932269372940 := by decide +kernel
theorem raw38 : launch 38 (weights 16) (front 38 16 false m38) =
    9992587138268889175458011995117499936515782082 := by decide +kernel
theorem narrow38 : Paid 38 16 0 m38 := by
  rw [Paid,quoteAt,if_pos rfl,synth38,raw38]
  decide +kernel
theorem wide38 : Paid 38 32 1 m38 ∧ Paid 38 64 2 m38 := by decide +kernel
theorem row38 : RowFits 38 := row mid38 narrow38 wide38.1 wide38.2

midState first37 37 6
theorem half37 : Middle 37 6 first37 :=
  initial (by decide) (by decide +kernel)
midState m37 37 12
theorem mid37 : Middle 37 12 m37 :=
  nextState (n := 6) half37 (by decide) (by decide +kernel)
theorem synth37 : launch 37 (weights 16) (front 37 16 true m37) =
    7280499121804017609409179865910554881935180989 := by decide +kernel
theorem raw37 : launch 37 (weights 16) (front 37 16 false m37) =
    7238203069122927235647168575885322220950891775 := by decide +kernel
theorem narrow37 : Paid 37 16 0 m37 := by
  rw [Paid,quoteAt,if_pos rfl,synth37,raw37]
  decide +kernel
theorem wide37 : Paid 37 32 1 m37 ∧ Paid 37 64 2 m37 := by decide +kernel
theorem row37 : RowFits 37 := row mid37 narrow37 wide37.1 wide37.2

midState first36 36 6
theorem half36 : Middle 36 6 first36 :=
  initial (by decide) (by decide +kernel)
midState m36 36 12
theorem mid36 : Middle 36 12 m36 :=
  nextState (n := 6) half36 (by decide) (by decide +kernel)
theorem synth36 : launch 36 (weights 16) (front 36 16 true m36) =
    5243808307262892795036753906886258714926877473 := by decide +kernel
theorem raw36 : launch 36 (weights 16) (front 36 16 false m36) =
    5212323246221037948170226252362336432442968220 := by decide +kernel
theorem narrow36 : Paid 36 16 0 m36 := by
  rw [Paid,quoteAt,if_pos rfl,synth36,raw36]
  decide +kernel
theorem wide36 : Paid 36 32 1 m36 ∧ Paid 36 64 2 m36 := by decide +kernel
theorem row36 : RowFits 36 := row mid36 narrow36 wide36.1 wide36.2

midState first35 35 6
theorem half35 : Middle 35 6 first35 :=
  initial (by decide) (by decide +kernel)
midState m35 35 12
theorem mid35 : Middle 35 12 m35 :=
  nextState (n := 6) half35 (by decide) (by decide +kernel)
theorem synth35 : launch 35 (weights 16) (front 35 16 true m35) =
    3753799421985595384714016191892410463330571435 := by decide +kernel
theorem raw35 : launch 35 (weights 16) (front 35 16 false m35) =
    3730491031659543728986255749497022720822468359 := by decide +kernel
theorem narrow35 : Paid 35 16 0 m35 := by
  rw [Paid,quoteAt,if_pos rfl,synth35,raw35]
  decide +kernel
theorem wide35 : Paid 35 32 1 m35 ∧ Paid 35 64 2 m35 := by decide +kernel
theorem row35 : RowFits 35 := row mid35 narrow35 wide35.1 wide35.2

midState first34 34 6
theorem half34 : Middle 34 6 first34 :=
  initial (by decide) (by decide +kernel)
midState m34 34 12
theorem mid34 : Middle 34 12 m34 :=
  nextState (n := 6) half34 (by decide) (by decide +kernel)
theorem synth34 : launch 34 (weights 16) (front 34 16 true m34) =
    2670005352503791375933060001956472341741419263 := by decide +kernel
theorem raw34 : launch 34 (weights 16) (front 34 16 false m34) =
    2652849708095181404523424999893865630997534947 := by decide +kernel
theorem narrow34 : Paid 34 16 0 m34 := by
  rw [Paid,quoteAt,if_pos rfl,synth34,raw34]
  decide +kernel
theorem wide34 : Paid 34 32 1 m34 ∧ Paid 34 64 2 m34 := by decide +kernel
theorem row34 : RowFits 34 := row mid34 narrow34 wide34.1 wide34.2

midState first33 33 6
theorem half33 : Middle 33 6 first33 :=
  initial (by decide) (by decide +kernel)
midState m33 33 12
theorem mid33 : Middle 33 12 m33 :=
  nextState (n := 6) half33 (by decide) (by decide +kernel)
theorem synth33 : launch 33 (weights 16) (front 33 16 true m33) =
    1886422365443808520992663257132502857636654869 := by decide +kernel
theorem raw33 : launch 33 (weights 16) (front 33 16 false m33) =
    1873871778516018553979767583714214253843929714 := by decide +kernel
theorem narrow33 : Paid 33 16 0 m33 := by
  rw [Paid,quoteAt,if_pos rfl,synth33,raw33]
  decide +kernel
theorem wide33 : Paid 33 32 1 m33 ∧ Paid 33 64 2 m33 := by decide +kernel
theorem row33 : RowFits 33 := row mid33 narrow33 wide33.1 wide33.2

midState first32 32 6
theorem half32 : Middle 32 6 first32 :=
  initial (by decide) (by decide +kernel)
midState m32 32 12
theorem mid32 : Middle 32 12 m32 :=
  nextState (n := 6) half32 (by decide) (by decide +kernel)
theorem narrow32 : Paid 32 16 0 m32 := by decide +kernel
theorem wide32 : Paid 32 32 1 m32 ∧ Paid 32 64 2 m32 := by decide +kernel
theorem row32 : RowFits 32 := row mid32 narrow32 wide32.1 wide32.2

midState m31 31 12
theorem mid31 : Middle 31 12 m31 :=
  initial (by decide) (by decide +kernel)
theorem narrow31 : Paid 31 16 0 m31 := by decide +kernel
theorem wide31 : Paid 31 32 1 m31 ∧ Paid 31 64 2 m31 := by decide +kernel
theorem row31 : RowFits 31 := row mid31 narrow31 wide31.1 wide31.2

midState m30 30 12
theorem mid30 : Middle 30 12 m30 :=
  initial (by decide) (by decide +kernel)
theorem narrow30 : Paid 30 16 0 m30 := by decide +kernel
theorem wide30 : Paid 30 32 1 m30 ∧ Paid 30 64 2 m30 := by decide +kernel
theorem row30 : RowFits 30 := row mid30 narrow30 wide30.1 wide30.2

midState m29 29 12
theorem mid29 : Middle 29 12 m29 :=
  initial (by decide) (by decide +kernel)
theorem checks29 : Paid 29 16 0 m29 ∧ Paid 29 32 1 m29 ∧ Paid 29 64 2 m29 := by decide +kernel
theorem row29 : RowFits 29 := row mid29 checks29.1 checks29.2.1 checks29.2.2

theorem checked (lo : 29 ≤ q) (hi : q ≤ 38) : RowFits q := by
  interval_cases q
  exacts [row29,row30,row31,row32,row33,row34,row35,row36,row37,row38]

theorem ceilings (hi : i < 3) (lo : 29 ≤ q) (hq : q ≤ 38) :
    marginal (owners i) q 1 ≤ Loss.units 200 (numerator i q) :=
  (checked lo hq i hi).bound (PWK.owner_route hi) (.inl rfl)

end
end Pair54.Row.Live.High.Cache.Slice
