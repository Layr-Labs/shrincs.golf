import ShrincsGolfCandidate.Match.PairedSlices
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Propose small opening tables from the
-- four weighted books. Consumers must check all used entries
-- independently against the rank expressions.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def field (u i : Nat) := (u >>> (4*i)) % 16
def base (u : Nat) :=
  field u 0 + 1 + (field u 1 + 1)*10 + (field u 2 + 1)*100 + (field u 3 + 1)*1000

def counts (w : Nat) : Array Nat := Id.run do
  let mut a := Array.replicate 10000 (0:Nat)
  let mut b := w
  for _ in [:w.log2/24+1] do
    let j := base b
    a := a.modify j (· + (b >>> 16) % 256)
    b := b >>> 24
  for step in [1,10,100,1000] do
    for j in [step:10000] do
      if j/step%10 != 0 then
        let r := a[j-step]!
        a := a.modify j (· + r)
  return a

def token (n : Nat) : Int :=
  if n == 0 then 0 else
    ↑(n <<< (164 * min 23 ((2*512^5/n^5).log2 / 2)))

def faces (w : Nat) : Array Int := Id.run do
  let t := counts w
  let mut z := t.map token
  for step in [1,10,100,1000] do
    for j in [:10000] do
      if j/step%10 != 9 then
        let r := z[j+step]!
        z := z.modify j (· - r)
  let mut out := Array.replicate 1024 (0:Int)
  for j in [:10000] do
    let r := z[j]!
    if r == 0 then continue
    let m := (if j%10 < 9 then 1 else 0) + (if j/10%10 < 9 then 2 else 0) +
             (if j/100%10 < 9 then 4 else 0) + (if j/1000 < 9 then 8 else 0)
    let x := if m &&& 6 == 6 then 0 else
      if m &&& 2 != 0 then t[9900+j%100]! else t[9990+j%10]!
    let y := t[j]!
    for a in [:8] do
      let g := r * (x^a:Nat)
      if g == 0 then continue
      for b in [:8-a] do
        out := out.modify (64*m+8*a+b) (· + g * (y^b:Nat))
  return out

def raw (data : Array Int) (u k : Nat) : Nat := Id.run do
  let mut f := k
  for i in [:4] do
    if field u i != 0 then f := f ||| (1 <<< i)
  let a := field u 1 + field u 2
  let b := field u 3 + field u 4
  let mut h : Int := 0
  for m in [:16] do
    if m &&& f == 0 then h := h + data[64*m+8*a+b]!
  return h.toNat <<< (9*field u 0)

def pack (width u : Nat) : Nat := Id.run do
  let mut p := 0
  for j in [:24] do
    let t := (u >>> (164*j)) % 2^164
    if t != 0 then p := p + (t <<< (width*j))
  return p

def fact (k : Nat) := [1,1,2,6,24,120,720,5040].getD k 0

def marks (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for a in [:n+1] do
    for b in [:n-a+1] do
      for c in [:n-a-b+1] do
        for d in [:n-a-b-c+1] do
          let e := n-a-b-c-d
          let j := a + 16*b + 256*c + 4096*d + 65536*e
          out := out.push (j, fact n / (fact a * fact b * fact c * fact d * fact e))
  return out

def first (w : Nat) : List (List Nat) := Id.run do
  let data := faces w
  let mut rows := Array.replicate 64 (Array.replicate 8 (0:Nat))
  for x in [1:8] do
    for (v,g) in marks x do
      let p := field v 4
      if p == 0 then continue
      let d := field v 0 + field v 1
      let price := (g*raw data v 0) <<< (field v 0 + 2*field v 2 + field v 3)
      rows := rows.modify (8*x+p) fun r => r.modify d (· + price)
  return (rows.map (·.toList)).toList

def entriesF : Nat := 0x400440401340310340302240311240320240303140312140321140230140104040313040322040331040400530301430310430202330211330320330203230112230121230230230304130213130122130231130240130305030314030423030432030341030150030400620301520310520202420111420220420203320121320230320204220113220122220131220340220205120214120123120232120341120450120406020515020424020433020542020451020460020401610510610302510211510220510203410112410121410230410304310113310122310131310340310305210114210123210132210241210450210406110115110224110233110242110351110660110807010616010425010334010343010452010561010970010702600511600620600503500412500521500530500504400413400422400431400540400405300414300423300432300441300550300606200515200324200433200442200551200760200907100516100425100334100243100352100561100a70101408000a17000526000335000344000353000662000a7100188000
def entriesR : Nat := 0x20036020126031026020216031116032016020306031206032106033006020045020135021035020225031125032025020315031215032115033015020405031305032205033105034005030054020144021044020234021134022034020324021224022124033024020414021314032214033114034014030504031404032304033204034104045004030063020153031053020243021143032043020333021233022133033033030423021323022223023123034023030513021413022313023213034113045013040603031503032403033303034203035103030162031062030252031152032052030342021242022142033042030432021332022232023132034032030522021422022322023222034122045022040612031512022412023312034212045112050702041602032502033402034302035202040261041161042061030351031251032151043051030441021341022241033141044041030531031431022331023231034131045031040621031521022421023321034221045121050711031611032511033411034311035211051701042601033501034401035301050360041260042160043060040450031350032250033150044050040540031440032340023240034140045040050630031530022430023330024230035130050720041620032520023420024320025220051710032610033510024410025310052700043600034500035400
def entriesS : Nat := 0x20045030135031035030225031125032025030315031215032115033015020405031305032205033105034005030054020144031044020234031134032034020324021224032124033024030414031314032214033114034014030504031404032304033204034104045004030063020153031053020243021143032043020333021233022133033033020423021323022223033123034023030513021413032313033213034113045013040603031503032403033303034203045103030162031062030252031152032052020342021242022142033042030432021332022232023132034032030522021422022322023222034122045022030612031512032412033312034212045112050702041602032502033402034302045202040261041161042061030351031251032151043051030441031341022241033141044041030531031431022331023231034131045031040621031521022421023321034221045121050711041611032511033411034311035211061701042601043501034401035301050360041260042160053060040450041350032250033150044050040540031440032340033240034140045040050630031530032430023330034230035130060720041620032520023420024320035220051710042610033510024410025310052700043600034500035400
def entriesW : Nat := 0x30027030117031017030207031107042007030036030126031026030216031116042016030306031206032106043006030045020135031035030225031125042025030315031215032115043015040405031305032205043105030054030144031044030234031134042034030324031224032124043024030414031314032214043114040504041404032304033204030063030153031053030243031143042043030333031233032133043033030423031323032223043123040513031413032313043213050603041503042403033303040072030162041062030252031152042052030342031242032142053042040432031332032232043132040522031422032322043222050612041512032412043312051602042502043402050171051071040261041161042061040351031251042151043051040441031341032241043141040531031431032331033231050621041521032421033321051611032511033411052601043501050270051170052070050360041260042160043060050450041350032250033150050540031440022340023240050630031530022430023330041620032520023420042610033510043600

open Lean Elab Command in
elab "proposeFirst " r:ident : command =>
  Split.proofTable r.getId (first entriesF)

proposeFirst frontRaw

noncomputable def proposed (b x p d : Nat) :=
  bundle b 5 24 (End.field 164 (High.Up.fetch (High.Up.fetch frontRaw (8*x+p) []) d 0))

theorem sampleF : proposed 832 3 2 0 = focus 832 3 2 0 ∧
    proposed (832*24) 3 1 1 = focus (832*24) 3 1 1 := by decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Propose the two second-column
-- price tables one occupancy group at a time.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def hit (n k j : Nat) :=
  let v := if n == 1 then min 1 k else
    if n == 2 then [0,0,2,6,14,30,62,126].getD k 0
    else [0,0,0,0,24,240,1560,8400].getD k 0
  if j == 0 then n^k-v else v

def shape (u m : Nat) :=
  hit 4 (field u 1) (m%2) * hit 2 (field u 2) (m/2%2) * hit 1 (field u 3) (m/4%2)

def plane (B C : Array Int) (x b : Nat) := (marks x).map fun (v,g) =>
  (v, g, (Array.range 8).map fun m =>
    (pack b (raw B v (2*m)), if C.isEmpty then 0 else pack b (raw C v (2*m))))

def second (sm : Bool) : List (List Nat) := Id.run do
  let B := faces (if sm then entriesR else entriesW)
  let C := if sm then faces entriesS else #[]
  let X := (Array.range 6).map fun x => plane B C x 256
  let Y := (Array.range 6).map fun y => plane B C y (256*24)
  let mut out := Array.replicate 216 ([] : List Nat)
  for x in [1:4] do
    for y in [x:7-x] do
      for z in [:7-x-y] do
        let mut row := Array.replicate 49 (0:Nat)
        let Z := marks z
        for (u,g,r) in X[x]! do
          for (v,h,s) in Y[y]! do
            for (w,f) in Z do
              let a := u+v+w
              let p := field a 4
              if p == 0 then continue
              let d := field a 0
              for m in [:8] do
                let t := shape a m
                if t == 0 then continue
                let (l,b) := r[m]!
                let (k,c) := s[m]!
                let cost := if sm then (20*l+15*b)*k+(15*l+6*b)*c else 15*l*k
                if cost != 0 then
                  row := row.modify (7*p+d) (· + g*h*f*t*cost)
        out := out.set! (36*x+6*y+z) row.toList
  return out.toList

-- 2026-12-19, Kasimir. Split large proof numerals at 6144-bit intervals.
open Lean in
def rearNumeral (x : Nat) : Expr := Id.run do
  let width := 6144
  if x < 2^width then return mkRawNatLit x
  let mut acc : Option Expr := none
  for i in [:x.log2 / width + 1] do
    let y := (x >>> (width*i)) &&& (2^width-1)
    if y != 0 then
      let k := (y ^^^ (y-1)).log2
      let term := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit (y >>> k)) (mkRawNatLit (width*i+k))
      acc := some (match acc with
        | none => term
        | some z => mkApp2 (mkConst ``Nat.add) z term)
  return acc.getD (mkRawNatLit 0)

open Lean Elab Command in
elab "proposeSecond " r:ident u:num : command =>
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, rearNumeral⟩
  Split.proofTable r.getId (second (u.getNat == 16))

proposeSecond rearR 16
proposeSecond rearW 32

noncomputable def proposedB (U x y z p d : Nat) :=
  let v := if Nat.beq U 16 then rearR else rearW
  High.Up.fetch (High.Up.fetch v (36*x+6*y+z) []) (7*p+d) 0

theorem sampleB : proposedB 32 1 2 0 2 0 = quickMix 32 1 2 0 2 0 ∧
    proposedB 16 1 1 1 1 1 = quickMix 16 1 1 1 1 1 := by decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Check both orientations of the
-- first score plane for each nonzero active count.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open High.Cache
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem scanned2 {n p d : Nat} {f : Nat → Nat → Bool}
    (h : (High.Cache.scan n fun a => High.Cache.scan (n-a) fun b => f (a+1) b) = true)
    (hp : 0 < p) (hd : p+d ≤ n) : f p d = true := by
  obtain _|p := p
  · omega
  exact High.Cache.scanned (i:=d) (m:=n-p) (f:=fun b => f (p+1) b)
    (High.Cache.scanned (m:=n) (i:=p) (f:=fun a => High.Cache.scan (n-a) fun b => f (a+1) b)
      h (by omega)) (by omega)

def checkF (x : Nat) :=
  High.Cache.scan x fun p => High.Cache.scan (x-p) fun d =>
    Nat.beq (proposed 832 x (p+1) d) (focus 832 x (p+1) d) &&
    Nat.beq (proposed (832*24) x (p+1) d) (focus (832*24) x (p+1) d)

theorem seven : checkF 7 = true := by decide +kernel

theorem readF {x p d : Nat} (h : checkF x = true) (hp : 0 < p) (hd : p+d ≤ x) :
    proposed 832 x p d = focus 832 x p d ∧
    proposed (832*24) x p d = focus (832*24) x p d := by
  have E := scanned2 (f:=fun a b =>
    Nat.beq (proposed 832 x a b) (focus 832 x a b) &&
    Nat.beq (proposed (832*24) x a b) (focus (832*24) x a b)) h hp hd
  simpa only [Bool.and_eq_true,Nat.beq_eq] using E

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Evaluate a full opening group using
-- the proposed tables for repeated occupancy prices.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def cacheSlice (U q x y A B Z i : ℕ) :=
  if validShape x y A B Z && Nat.ble Z (q-x-y) && Nat.ble B y && Nat.ble A x then
    tally (y-B+1) fun H => tally (x-A+1) fun D =>
      if Nat.ble (D+H) i && Nat.ble (i-(D+H)) (q-x-y-Z) then
        Nat.mul (splitAt U (q-x-y) Z)
          (Nat.mul (Nat.mul (extra U (q-x-y-Z) (i-(D+H))) (Nat.pow 512 (21-(x+y+A+B))))
            (Nat.mul (proposed 832 x A D) (proposed (832*24) y B H)))
      else 0
  else 0

def cacheEarly (U q A B Z i : ℕ) :=
  tally (q+1) fun x => tally (q-x+1) fun y =>
    if validShape x y A B Z then Nat.mul (pairWeight q x y) (cacheSlice U q x y A B Z i)
    else 0

def price (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  let A (x y z i : ℕ) := force z fun w => cacheEarly U q x y w i
  let B (x y z a b : ℕ) := force z fun w => proposedB U x y w a b
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then pile v q e n i a b A B else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

def AllF := ∀ x X D, x ≤ 7 → 0 < X → X+D ≤ x →
  proposed 832 x X D = focus 832 x X D ∧
  proposed (832*24) x X D = focus (832*24) x X D

def AllB (U : ℕ) := ∀ x y z p d, 0 < x → x ≤ y → x+y+z ≤ 6 → 0 < p → p+d ≤ x+y+z →
  proposedB U x y z p d = quickMix U x y z p d

theorem candidate_left (h : AllF) (U q x y A B z i : ℕ) :
    cacheSlice U q x y A B z i = fineSlice U q x y A B z i := by
  unfold cacheSlice fineSlice
  split
  next e =>
    simp only [Bool.and_eq_true,validShape_iff,Terms.counts,Nat.ble_eq] at e
    simp only [tally_eq]
    refine sum_congr rfl fun H hH => sum_congr rfl fun D hD => ?_
    have := mem_range.mp hH
    have := mem_range.mp hD
    rw [(h x A D (by omega) (by omega) (by omega)).1,
      (h y B H (by omega) (by omega) (by omega)).2]
  · rfl

theorem candidate_early (h : AllF) (U q : ℕ) : cacheEarly U q = fineEarly U q := by
  funext A B z i
  simp only [cacheEarly,fineEarly,candidate_left h]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. The proposed tables are
-- interchangeable with the rank definitions on all retained keys.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem candidate_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows)
    (hf : AllF) (hb : AllB U) :
    price c j U q u y p d e v = testPart c j U q u y p d e v := by
  rw [← livePart_eq]
  simp only [price,livePart,candidate_early hf,Radix.force_eq]
  refine congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  refine walk_congr q (fun n i a b hn _ ha hab => ?_)
  split
  · rw [pile_eq,pile_eq]
    refine congrArg (· * _) ?_
    unfold gang
    refine gather_congr n (fun x y hx hy hxy => ?_)
    try dsimp only
    rw [hb x y (n-x-y) a b hx hy (by omega) ha (by omega)]
  · rfl

theorem priceParts_le (c : ClassMap) (l U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) (hd : 0 < d)
    (hf : AllF) (hb : AllB U) :
    ∑ j ∈ range l, price c j U q u y p d e v ≤ pairedTest U q u y p d e v := by
  simp only [candidate_eq c _ U q u y p d e v hf hb]
  exact testParts_le c l U q u y p d e v g hu hq hv hd

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Check all allowed post-opening
-- counts for one triple of group sizes.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def checkB (U x y z : Nat) :=
  High.Cache.scan (x+y+z) fun p => High.Cache.scan (x+y+z-p) fun d =>
    Nat.beq (proposedB U x y z (p+1) d) (quickMix U x y z (p+1) d)

theorem readB {U x y z p d : Nat} (h : checkB U x y z = true)
    (hp : 0 < p) (hd : p+d ≤ x+y+z) :
    proposedB U x y z p d = quickMix U x y z p d := by
  have E := scanned2 (f:=fun a b =>
    Nat.beq (proposedB U x y z a b) (quickMix U x y z a b)) h hp hd
  simpa only [Nat.beq_eq] using E

theorem check332 : checkB 32 3 3 0 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
