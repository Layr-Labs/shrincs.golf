-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Decoded7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 1000000
namespace Pair54.Stripe.Column
/- Compare the original packed rows with an equivalent evaluator. Adjacent
   histogram entries share list tails. Both the visitor sweep and the law
   iterate over their coefficients directly, carrying the column index. -/

open Flow Fold

noncomputable def tailD {α : Type} (l : List α) := List.rec (motive := fun _ => List α) [] (fun _ t _ => t) l
noncomputable def fetch {α : Type} (l : List α) (n : Nat) (d : α) : α :=
  List.rec (motive := fun _ => α) d (fun x _ _ => x) (Nat.rec l (fun _ t => tailD t) n)

noncomputable def dotAt (xs : List Nat) (v : Nat → Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih j => Nat.add (Nat.mul a (v j)) (ih (Nat.succ j))) xs
noncomputable def col (n l : Nat) (v : Rows) (i e : Nat) :=
  (List.range (l+1-i)).foldr (fun j t =>
    Nat.add (fetch (fetch v (ix i j) []) e 0) (Nat.shiftLeft t (384*n))) 0
noncomputable def turn (n l : Nat) (v : Rows) (i e h : Nat) :=
  Nat.rec (motive := fun _ => Nat) (col n l v i e)
    (fun _ z => down (mask (n*(l+1-i)))
       (Nat.add (Nat.mul 7 z) (Nat.shiftRight z (384*n))) 3) h
noncomputable def scan (n l : Nat) (v : Rows) (h o i : Nat) :=
  down (mask n) (dotAt (outs o) (fun e => Nat.land (turn n l v i e h) (mask n)) 0) (3*o)
noncomputable def nextRow (q l n : Nat) (law v : Rows) : Rows :=
  cells q l fun a b h =>
    force h fun h => force (q-a-b-h) fun o =>
    down (mask n) (dotAt (fetch law (ix a b) []) (scan n l v h o) 1) 176

theorem fetch_eq {α : Type} : @List.getD α = @fetch α := by
  funext l n d
  have shift (m : Nat) (r : List α) :
      Nat.rec (motive := fun _ => List α) r (fun _ t => tailD t) (m+1) = Nat.rec (motive := fun _ => List α) (tailD r) (fun _ t => tailD t) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg tailD ih
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    unfold fetch
    rw [shift]
    change _ = fetch (tailD l) n d
    rw [← ih]
    cases l <;> rfl

theorem indexed (xs : List Nat) (v : Nat → Nat) (j : Nat) :
    (xs.zipIdx j).foldr (fun p t => Nat.add (Nat.mul p.1 (v p.2)) t) 0 = dotAt xs v j := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => exact congrArg (Nat.add (a * v j)) (ih (j+1))

theorem sweep_eq : sweep = scan := by
  funext n l v h o i
  have hr : roll = turn := by
    funext a b r c d f
    unfold roll turn column col atH
    simp only [fetch_eq]
  unfold sweep scan
  rw [hr]
  exact congrArg (fun z => down (mask n) z (3*o))
    (indexed (outs o) (fun e => Nat.land (turn n l v i e h) (mask n)) 0)

theorem weighted (xs : List Nat) (v : Nat → Nat) (j : Nat) :
    (xs.zipIdx j).foldr (fun p t => Nat.add (Nat.mul p.1 (force (p.2+1) v)) t) 0 = dotAt xs v (j+1) := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => exact congrArg (Nat.add (a * v (j+1))) (ih (j+1))

theorem step_eq : step = nextRow := by
  funext q l n law v
  unfold step nextRow applyLaw
  simp only [sweep_eq, fetch_eq, weighted]

-- The intermediate rows are transparent definitions of successive steps.
-- Group them here without asking the elaborator for generated unfold lemmas.
def five (f : Rows → Rows) (v : Rows) := f (f (f (f (f v))))
def six (f : Rows → Rows) (v : Rows) := f (five f v)


noncomputable def atHK (v : Rows) (i j e : Nat) := fetch (fetch v (ix i j) []) e 0
theorem atH_eq : atH = atHK := by
  unfold atH atHK
  simp only [fetch_eq]

noncomputable def productK (q l a : Nat) (hv hp v p : Rows) (prob : Bool) :=
  (List.range (l+1-a)).foldr (fun b t =>
    (List.range (q+1-a-b)).foldr (fun h z =>
      force (Header.get q hv a b h) fun w => if w == 0 then z else
      force (atHK v a b h) fun x =>
        let y := if prob then upper (atHK p a b h) x else x
        let c := if prob then Header.get q hp a b h else w
        Nat.add (Nat.mul c (stretch y)) z) t) 0
theorem product_eq : product = productK := by
  unfold product productK
  simp only [atH_eq]

noncomputable def fuseK (q l : Nat) (hv hp v p : Rows) (dv dp mult : Nat) (labels : Rows) :=
  labels.zipIdx.foldr (fun row z =>
    force (row.2+1) fun a =>
      let mul := productK q l a hv hp v p
      force (mul false) fun x => force (mul true) fun y =>
        Nat.add (gather (mult*x) (mult*y) (dv*2^196) (dp*2^196) row.1) z) 0
theorem fuse_eq : fuse = fuseK := by
  unfold fuse fuseK
  simp only [product_eq]

end Pair54.Stripe.Column

namespace Pair54.Stripe.Column
open Flow Fold

/- Read the two four-bit indices and the coefficient in one list recursion.
   Starting from column zero, keep b + 1 as a direct argument. The variable
   offsets e and h still use force so overlapping visits share a suffix. -/
private theorem forward {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by
  rfl

noncomputable def poly (m : Nat) (xs : List Nat) (v : Nat → Nat → Nat) :=
  down m (List.rec (motive := fun _ => Nat) 0 (fun x _ z =>
    force (Nat.mod x 16) fun i => force (Nat.mod (Nat.shiftRight x 4) 16) fun j =>
    Nat.add (Nat.mul (Nat.shiftRight x 8) (v i j)) z) xs) 176

theorem poly_eq : dotFast = poly := by
  funext m xs v
  unfold dotFast poly
  apply congrArg (fun z => down m z 176)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (fun z => force (a%16) fun i => force ((a >>> 4)%16) fun j =>
      Nat.add (Nat.mul (a >>> 8) (v i j)) z) ih

noncomputable def advK (m l : Nat) (v : Rows) (i h : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun b e => atHK v i b e)
    (fun _ prev b e => cond (Nat.ble (Nat.add i b) l)
      (down m (Nat.add (Nat.mul 14 (prev b e)) (Nat.add
        (prev (Nat.add b 1) e)
        (force (Nat.add e 1) (prev b)))) 4) 0) h
theorem adv_eq : adv = advK := by
  unfold adv advK
  simp only [atH_eq, forward]

noncomputable def restK (m l : Nat) (v : Rows) (i h o : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (advK m l v i h 0)
    (fun _ prev e => down m (Nat.add (Nat.mul 14 (prev e))
      (Nat.mul 2 (force (Nat.add e 1) prev))) 4) o
theorem rest_eq : rest = restK := by
  unfold rest restK
  simp only [adv_eq]

noncomputable def mixFastK (q l m : Nat) (v left right : Rows) (a b h : Nat) :=
  force (q-a-b-h) fun o =>
    let val := fun (law : Rows) => poly m (fetch law (12*a+b) [])
      fun i j => restK m l v i h o j
    down m (5*val left + 3*val right) 3
theorem mixFast_eq : mixFast = mixFastK := by
  unfold mixFast mixFastK
  simp only [fetch_eq, poly_eq, rest_eq]

noncomputable def extendFastK (q l m y z : Nat) (v left right : Rows) (a j : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun b h => cond (Nat.ble (Nat.add a b) l) (mixFastK q l m v left right a b h) 0)
    (fun _ prev b h => cond (Nat.ble (Nat.add a b) l)
      (down m (Nat.add (Nat.mul y (prev (Nat.add b 1) h))
        (Nat.add (Nat.mul (3*y+4*z) (force (Nat.add h 1) (prev b))) (Nat.mul (12*(y+z)) (prev b h)))) 10) 0) j
theorem extendFast_eq : extendFast = extendFastK := by
  unfold extendFast extendFastK
  simp only [mixFast_eq, forward]

noncomputable def startFastK (q l m w x y z : Nat) (v zero left right : Rows) (s : Nat) :=
  let one := fun j =>
    let c := choose s j * w^j * x^(s-j)
    cond (Nat.beq c 0) 0 (Nat.mul c (poly m (fetch zero (12*j+(s-j)) [])
      fun a h => force (q-s) fun d => extendFastK q l m y z v left right a d 0 h))
  choose q s * ((List.range (min s 7 + 1)).map one).sum

theorem startFast_eq : startFast = startFastK := by
  unfold startFast startFastK
  simp only [fetch_eq, poly_eq, extendFast_eq]

end Pair54.Stripe.Column

namespace Pair54.Stripe.Column
open Flow Header

/- Iterate directly over the indices of a right fold, preserving its order
   and initial value even for the empty range. -/
noncomputable def indices (f : Nat → Nat → Nat) (init n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => init)
    (fun _ ih j => f j (ih (Nat.succ j))) n

theorem fold_indices (n : Nat) (f : Nat → Nat → Nat) (init : Nat) :
    (List.range n).foldr f init = indices f init n 0 := by
  rw [List.range_eq_range']
  suffices ∀ j, (List.range' j n).foldr f init = indices f init n j from this 0
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    exact congrArg (f j) (ih (j+1))

noncomputable def spaces (w n v : Nat) :=
  indices (fun j t =>
    Nat.add (Nat.mod (Nat.shiftRight v (Nat.mul w j)) (Nat.pow 2 w))
      (Nat.shiftLeft t 800)) 0 (Nat.succ n) 0

theorem spaces_eq : Header.expand = spaces := by
  funext w n v
  unfold Header.expand spaces
  rw [fold_indices]
  rfl

noncomputable def move (q m n p : Nat) (last : Bool) :=
  let u := if last then 7 else 14
  let v := if last then 1 else 2
  let B := Nat.add u (Nat.shiftLeft v 800)
  indices (fun h z =>
    let c := Nat.mod (Nat.shiftRight p (Nat.mul 800 h)) (Nat.pow 2 800)
    let f := Nat.add (Nat.mul u z) (Nat.shiftLeft z (bit q))
    Nat.land m (Nat.add (Nat.mul c (Nat.pow B (Nat.sub n h)))
      (if last then f else Nat.add f (Nat.shiftLeft z 800)))) 0 (Nat.succ n) 0

theorem move_eq : transport = move := by
  funext q m n p last
  unfold transport move
  simp only [fold_indices]
  <;> rfl

noncomputable def headRows (q cap : Nat) (env gs : Rows) (tags : List Nat) (arms : Rows) :=
  let mixed := tags.map fun tag =>
    force (tag%16) fun g => force ((tag >>> 4)%16) fun d =>
      let p := env.foldr (fun r t =>
        let w := if r.getD 4 0 == 0 then gs else gs.drop 16
        r.getD 3 0 * (r.getD 0 0 ^ d * ((w.getD (tag >>> 8) []).foldr (fun t z =>
          force (t%32) fun s => if s+d > q then z else
            choose q s * choose (q-s) d * spaces 320 s (t >>> 5) *
              (r.getD 2 0 + (r.getD 1 0 <<< 800))^(q-s-d) + z) 0)) + t) 0
      move q (2^(bit q*cap)-1) (q-g) p false
  arms.map fun row => row.foldr (fun t z =>
    Nat.add (Nat.mul (fetch mixed (t%256) 0) (spaces 192 10 (t >>> 8))) z) 0

theorem headRows_eq : layer = headRows := by
  funext q cap env gs tags arms
  unfold layer headRows blend background
  simp only [fetch_eq, spaces_eq, move_eq]

noncomputable def finalRows (q : Nat) (v tags : List Nat) (coeff : Rows) :=
  let ft := tags.map fun tag =>
    let n := tag%16
    let b := (tag >>> 4)%16
    let p := (v.getD (tag >>> 8) 0 >>> (bit q*b)) % 2^(bit q)
    move q (2^(bit q*5)-1) (q-n) p true
  coeff.map fun row => row.foldr (fun t z =>
    Nat.add (Nat.mul (fetch ft (t%256) 0) (t >>> 8)) z) 0

theorem finalRows_eq : lastStep = finalRows := by
  funext q v tags coeff
  unfold lastStep finalRows further
  simp only [fetch_eq, move_eq]


end Pair54.Stripe.Column

namespace Pair54.Stripe.Column
open Flow Fold Header

/- The two coefficient widths and index fields are independent of the load.
   Check the expanded lists once, keeping the index with its coefficient. -/
abbrev Terms := List (List (Nat × Nat))

def groupTerm (t : Nat) := (t%32, Header.expand 320 (t%32) (t >>> 5))
def armTerm (t : Nat) := (t%256, Header.expand 192 10 (t >>> 8))

open Lean Elab Command in
def emitTerms (label : Name) (xs : Terms) : CommandElabM Unit := do
  let n := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) n n
  let row := mkApp (mkConst ``List [.zero]) pair
  let term := fun (x : Nat × Nat) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) n n (mkRawNatLit x.1) (mkRawNatLit x.2)
  let value := ShareCommon.shareCommon' (mkListLit row (xs.map fun r => mkListLit pair (r.map term)))
  let name := (← getCurrNamespace) ++ label
  liftCoreM <| addDecl <| .defnDecl {name, levelParams := [], type := mkConst ``Terms, value, hints := .abbrev, safety := .safe}

noncomputable def stored (q cap : Nat) (env : Rows) (gs : Terms) (tags : List Nat) (arms : Terms) :=
  let mixed := tags.map fun tag =>
    force (tag%16) fun g => force ((tag >>> 4)%16) fun d =>
      let p := env.foldr (fun r t =>
        let w := if r.getD 4 0 == 0 then gs else gs.drop 16
        r.getD 3 0 * (r.getD 0 0 ^ d * ((w.getD (tag >>> 8) []).foldr (fun t z =>
          force t.1 fun s => if s+d > q then z else
            choose q s * choose (q-s) d * t.2 *
              (r.getD 2 0 + (r.getD 1 0 <<< 800))^(q-s-d) + z) 0)) + t) 0
      move q (2^(bit q*cap)-1) (q-g) p false
  arms.map fun row => row.foldr (fun t z =>
    Nat.add (Nat.mul (fetch mixed t.1 0) t.2) z) 0

private theorem group_lookup (gs : Rows) (b : Bool) (i : Nat) :
    (if b then gs.map (List.map groupTerm) else (gs.map (List.map groupTerm)).drop 16).getD i [] =
      ((if b then gs else gs.drop 16).getD i []).map groupTerm := by
  have aux (xs : Rows) :
      (xs.map (List.map groupTerm)).getD i [] = (xs.getD i []).map groupTerm := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i]? <;> rfl
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, ← List.map_drop, aux]

private theorem useIndex {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := rfl

theorem stored_eq (q cap : Nat) (env gs : Rows) (tags : List Nat) (arms : Rows) :
    layer q cap env gs tags arms =
      stored q cap env (gs.map (List.map groupTerm)) tags (arms.map (List.map armTerm)) := by
  rw [headRows_eq]
  unfold headRows stored
  simp only [group_lookup, List.map_map, Function.comp_def, List.foldr_map, groupTerm, armTerm, spaces_eq, useIndex]

private theorem withTerms (q cap : Nat) (env gs : Rows) (tags : List Nat) (arms : Rows)
    {g a : Terms} (eg : gs.map (List.map groupTerm) = g) (ea : arms.map (List.map armTerm) = a) :
    layer q cap env gs tags arms = stored q cap env g tags a := by
  rw [← eg, ← ea]
  exact stored_eq _ _ _ _ _ _

private theorem group_eq : groupTerm = fun t => (t%32, spaces 320 (t%32) (t >>> 5)) := by
  unfold groupTerm
  simp only [spaces_eq]

private theorem arm_eq : armTerm = fun t => (t%256, spaces 192 10 (t >>> 8)) := by
  unfold armTerm
  simp only [spaces_eq]

run_cmd emitTerms `R2U64K0gs ((Packed.expand 5 320 9 Packed.R2U64K0gsinput).map (List.map groupTerm))
theorem R2U64K0gs_eq : Packed.R2U64K0gs.map (List.map groupTerm) = R2U64K0gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel
run_cmd emitTerms `R2U64K0arms ((Packed.expand 8 192 8 Packed.R2U64K0armsinput).map (List.map armTerm))
theorem R2U64K0arms_eq : Packed.R2U64K0arms.map (List.map armTerm) = R2U64K0arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U64K0 in
theorem layerR2U64K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U64K0gs tags R2U64K0arms := by
  exact withTerms q cap env gs tags arms R2U64K0gs_eq R2U64K0arms_eq

run_cmd emitTerms `R2U64K1gs ((Packed.expand 5 320 9 Packed.R2U64K1gsinput).map (List.map groupTerm))
theorem R2U64K1gs_eq : Packed.R2U64K1gs.map (List.map groupTerm) = R2U64K1gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel
run_cmd emitTerms `R2U64K1arms ((Packed.expand 8 192 8 Packed.R2U64K1armsinput).map (List.map armTerm))
theorem R2U64K1arms_eq : Packed.R2U64K1arms.map (List.map armTerm) = R2U64K1arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U64K1 in
theorem layerR2U64K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U64K1gs tags R2U64K1arms := by
  exact withTerms q cap env gs tags arms R2U64K1gs_eq R2U64K1arms_eq

run_cmd emitTerms `R2U32K0gs ((Packed.expand 5 320 9 Packed.R2U32K0gsinput).map (List.map groupTerm))
theorem R2U32K0gs_eq : Packed.R2U32K0gs.map (List.map groupTerm) = R2U32K0gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U32K0 in
theorem layerR2U32K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U32K0gs tags R2U64K0arms := by
  exact withTerms q cap env gs tags arms R2U32K0gs_eq R2U64K0arms_eq

run_cmd emitTerms `R2U32K1gs ((Packed.expand 5 320 9 Packed.R2U32K1gsinput).map (List.map groupTerm))
theorem R2U32K1gs_eq : Packed.R2U32K1gs.map (List.map groupTerm) = R2U32K1gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U32K1 in
theorem layerR2U32K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U32K1gs tags R2U64K1arms := by
  exact withTerms q cap env gs tags arms R2U32K1gs_eq R2U64K1arms_eq

run_cmd emitTerms `R2U16K0arms ((Packed.expand 8 192 8 Packed.R2U16K0armsinput).map (List.map armTerm))
theorem R2U16K0arms_eq : Packed.R2U16K0arms.map (List.map armTerm) = R2U16K0arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U16K0 in
theorem layerR2U16K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U32K0gs tags R2U16K0arms := by
  exact withTerms q cap env gs tags arms R2U32K0gs_eq R2U16K0arms_eq

run_cmd emitTerms `R2U16K1arms ((Packed.expand 8 192 8 Packed.R2U16K1armsinput).map (List.map armTerm))
theorem R2U16K1arms_eq : Packed.R2U16K1arms.map (List.map armTerm) = R2U16K1arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R2U16K1 in
theorem layerR2U16K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R2U32K1gs tags R2U16K1arms := by
  exact withTerms q cap env gs tags arms R2U32K1gs_eq R2U16K1arms_eq

run_cmd emitTerms `R3U64K0gs ((Packed.expand 5 320 9 Packed.R3U64K0gsinput).map (List.map groupTerm))
theorem R3U64K0gs_eq : Packed.R3U64K0gs.map (List.map groupTerm) = R3U64K0gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel
run_cmd emitTerms `R3U64K0arms ((Packed.expand 8 192 8 Packed.R3U64K0armsinput).map (List.map armTerm))
theorem R3U64K0arms_eq : Packed.R3U64K0arms.map (List.map armTerm) = R3U64K0arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R3U64K0 in
theorem layerR3U64K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K0gs tags R3U64K0arms := by
  exact withTerms q cap env gs tags arms R3U64K0gs_eq R3U64K0arms_eq

run_cmd emitTerms `R3U64K1gs ((Packed.expand 5 320 9 Packed.R3U64K1gsinput).map (List.map groupTerm))
theorem R3U64K1gs_eq : Packed.R3U64K1gs.map (List.map groupTerm) = R3U64K1gs := by
  rw [group_eq]
  apply beq_iff_eq.mp
  decide +kernel
run_cmd emitTerms `R3U64K1arms ((Packed.expand 8 192 8 Packed.R3U64K1armsinput).map (List.map armTerm))
theorem R3U64K1arms_eq : Packed.R3U64K1arms.map (List.map armTerm) = R3U64K1arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R3U64K1 in
theorem layerR3U64K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K1gs tags R3U64K1arms := by
  exact withTerms q cap env gs tags arms R3U64K1gs_eq R3U64K1arms_eq


open Pair54.Fold.R3U32K0 in
theorem layerR3U32K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K0gs tags R3U64K0arms := by
  exact withTerms q cap env gs tags arms R3U64K0gs_eq R3U64K0arms_eq


open Pair54.Fold.R3U32K1 in
theorem layerR3U32K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K1gs tags R3U64K1arms := by
  exact withTerms q cap env gs tags arms R3U64K1gs_eq R3U64K1arms_eq

run_cmd emitTerms `R3U16K0arms ((Packed.expand 8 192 8 Packed.R3U16K0armsinput).map (List.map armTerm))
theorem R3U16K0arms_eq : Packed.R3U16K0arms.map (List.map armTerm) = R3U16K0arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R3U16K0 in
theorem layerR3U16K0 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K0gs tags R3U16K0arms := by
  exact withTerms q cap env gs tags arms R3U64K0gs_eq R3U16K0arms_eq

run_cmd emitTerms `R3U16K1arms ((Packed.expand 8 192 8 Packed.R3U16K1armsinput).map (List.map armTerm))
theorem R3U16K1arms_eq : Packed.R3U16K1arms.map (List.map armTerm) = R3U16K1arms := by
  rw [arm_eq]
  apply beq_iff_eq.mp
  decide +kernel

open Pair54.Fold.R3U16K1 in
theorem layerR3U16K1 (q cap : Nat) :
    layer q cap env gs tags arms = stored q cap env R3U64K1gs tags R3U16K1arms := by
  exact withTerms q cap env gs tags arms R3U64K1gs_eq R3U16K1arms_eq

end Pair54.Stripe.Column
set_option maxHeartbeats 0


namespace Pair54.Stripe.Column
open Flow Fold

/- Each input row is a fixed linear form in the visitor counts. Compile its
   sparse terms once, including both indices. The following equalities check
   the generated functions on arbitrary arguments by definitional equality. -/
abbrev EvalRow := (Nat → Nat → Nat) → Nat

noncomputable def linear (xs : List Nat) (v : Nat → Nat → Nat) :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ z =>
    Nat.add (Nat.mul (Nat.shiftRight x 8)
      (v (Nat.mod x 16) (Nat.mod (Nat.shiftRight x 4) 16))) z) xs

open Lean Elab Command in
private partial def entries (e : Expr) : CommandElabM (List Expr) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return a :: (← entries l)
  | _ => throwError "expected a literal list"

open Lean Elab Command in
private def emitLinear (label source : Name) : CommandElabM Unit := do
  let some rows := (← getConstInfo source).value? | throwError "expected a definition"
  let xs ← (← entries rows).mapM fun r => do
    (← entries r).mapM fun a => do
      let some n := a.rawNatLit? | throwError "expected a literal coefficient"
      pure n
  let row ← liftCoreM do mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let ty := mkConst ``EvalRow
  let expr := fun (l : List Nat) =>
    mkLambda `v BinderInfo.default row (l.foldr (fun x z =>
      let cell := mkApp2 (mkBVar 0) (mkRawNatLit (x % 16)) (mkRawNatLit ((x >>> 4) % 16))
      mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit (x >>> 8)) cell) z) (mkRawNatLit 0))
  let value := ShareCommon.shareCommon' (mkListLit ty (xs.map expr))
  let name := (← getCurrNamespace) ++ label
  liftCoreM <| addDecl <| .defnDecl {name, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty, value, hints := .abbrev, safety := .safe}

theorem poly_linear (m : Nat) (xs : List Nat) (v : Nat → Nat → Nat) :
    poly m xs v = down m (linear xs v) 176 := by
  unfold poly linear
  apply congrArg (fun z => down m z 176)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (Nat.add (Nat.mul (Nat.shiftRight a 8)
      (v (Nat.mod a 16) (Nat.mod (Nat.shiftRight a 4) 16)))) ih

theorem fetch_linear (xs : Rows) (i : Nat) :
    linear (fetch xs i []) = fetch (xs.map linear) i (fun _ => 0) := by
  simp only [← fetch_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl
noncomputable def mixRows (q l m : Nat) (v : Rows) (left right : List EvalRow) (a b h : Nat) :=
  force (q-a-b-h) fun o =>
    let val := fun (law : List EvalRow) => down m (fetch law (12*a+b) (fun _ => 0)
      (fun i j => restK m l v i h o j)) 176
    down m (5*val left + 3*val right) 3

noncomputable def extendRows (q l m y z : Nat) (v : Rows) (left right : List EvalRow) (a j : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun b h => cond (Nat.ble (Nat.add a b) l) (mixRows q l m v left right a b h) 0)
    (fun _ prev b h => cond (Nat.ble (Nat.add a b) l)
      (down m (Nat.add (Nat.mul y (prev (Nat.add b 1) h))
        (Nat.add (Nat.mul (3*y+4*z) (force (Nat.add h 1) (prev b))) (Nat.mul (12*(y+z)) (prev b h)))) 10) 0) j

noncomputable def startRows (q l m w x y z : Nat) (v zero : Rows) (left right : List EvalRow) (s : Nat) :=
  let one := fun j =>
    let c := choose s j * w^j * x^(s-j)
    cond (Nat.beq c 0) 0 (Nat.mul c (poly m (fetch zero (12*j+(s-j)) [])
      fun a h => force (q-s) fun d => extendRows q l m y z v left right a d 0 h))
  choose q s * ((List.range (min s 7 + 1)).map one).sum


theorem startRows_eq (q l m w x y z : Nat) (v zero a b : Rows)
    : startFast q l m w x y z v zero a b =
      startRows q l m w x y z v zero (a.map linear) (b.map linear) := by
  rw [startFast_eq]
  unfold startFastK startRows extendFastK extendRows mixFastK mixRows
  simp only [poly_linear, fetch_linear]

run_cmd emitLinear `tableFine2a1 ``Pair54.Stripe.Fine2a1
theorem tableFine2a1_eq : List.map linear Pair54.Stripe.Fine2a1 = tableFine2a1 := by rfl

run_cmd emitLinear `tableFine2a2 ``Pair54.Stripe.Fine2a2
theorem tableFine2a2_eq : List.map linear Pair54.Stripe.Fine2a2 = tableFine2a2 := by rfl

run_cmd emitLinear `tableFine2a3 ``Pair54.Stripe.Fine2a3
theorem tableFine2a3_eq : List.map linear Pair54.Stripe.Fine2a3 = tableFine2a3 := by rfl

run_cmd emitLinear `tableFine1a1 ``Pair54.Stripe.Fine1a1
theorem tableFine1a1_eq : List.map linear Pair54.Stripe.Fine1a1 = tableFine1a1 := by rfl

run_cmd emitLinear `tableFine1a2 ``Pair54.Stripe.Fine1a2
theorem tableFine1a2_eq : List.map linear Pair54.Stripe.Fine1a2 = tableFine1a2 := by rfl

run_cmd emitLinear `tableFine1a3 ``Pair54.Stripe.Fine1a3
theorem tableFine1a3_eq : List.map linear Pair54.Stripe.Fine1a3 = tableFine1a3 := by rfl

run_cmd emitLinear `tableFine0a1 ``Pair54.Stripe.Fine0a1
theorem tableFine0a1_eq : List.map linear Pair54.Stripe.Fine0a1 = tableFine0a1 := by rfl

run_cmd emitLinear `tableFine0a2 ``Pair54.Stripe.Fine0a2
theorem tableFine0a2_eq : List.map linear Pair54.Stripe.Fine0a2 = tableFine0a2 := by rfl

run_cmd emitLinear `tableFine0a3 ``Pair54.Stripe.Fine0a3
theorem tableFine0a3_eq : List.map linear Pair54.Stripe.Fine0a3 = tableFine0a3 := by rfl

run_cmd emitLinear `tableFork2a1 ``Pair54.Stripe.Fork2a1
theorem tableFork2a1_eq : List.map linear Pair54.Stripe.Fork2a1 = tableFork2a1 := by rfl

run_cmd emitLinear `tableFork2a2 ``Pair54.Stripe.Fork2a2
theorem tableFork2a2_eq : List.map linear Pair54.Stripe.Fork2a2 = tableFork2a2 := by rfl

run_cmd emitLinear `tableFork2a3 ``Pair54.Stripe.Fork2a3
theorem tableFork2a3_eq : List.map linear Pair54.Stripe.Fork2a3 = tableFork2a3 := by rfl

run_cmd emitLinear `tableFork0a1 ``Pair54.Stripe.Fork0a1
theorem tableFork0a1_eq : List.map linear Pair54.Stripe.Fork0a1 = tableFork0a1 := by rfl

run_cmd emitLinear `tableFork0a2 ``Pair54.Stripe.Fork0a2
theorem tableFork0a2_eq : List.map linear Pair54.Stripe.Fork0a2 = tableFork0a2 := by rfl

run_cmd emitLinear `tableFork0a3 ``Pair54.Stripe.Fork0a3
theorem tableFork0a3_eq : List.map linear Pair54.Stripe.Fork0a3 = tableFork0a3 := by rfl

end Pair54.Stripe.Column

namespace Pair54.Stripe.Q3
open Flow Fold Clip Header
namespace Fine2
noncomputable def law : Rows := Packed.Fine2law
noncomputable def base : Rows := Packed.Fine2base
run_cmd stages 3 7 79 12 (Packed.expand 0 384 8 Packed.Fine2lawinput) (Packed.expand 0 384 8 Packed.Fine2baseinput)
theorem initOK : same (cells 3 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 3 7 79 law v0) v1 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m2 : same (Stripe.step 3 7 79 law v1) v2 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m3 : same (Stripe.step 3 7 79 law v2) v3 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m4 : same (Stripe.step 3 7 79 law v3) v4 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m5 : same (Stripe.step 3 7 79 law v4) v5 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m6 : same (Stripe.step 3 7 79 law v5) v6 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m7 : same (Stripe.step 3 7 79 law v6) v7 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m8 : same (Stripe.step 3 7 79 law v7) v8 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m9 : same (Stripe.step 3 7 79 law v8) v9 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m10 : same (Stripe.step 3 7 79 law v9) v10 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m11 : same (Stripe.step 3 7 79 law v10) v11 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m12 : same (Stripe.step 3 7 79 law v11) v12 = true := by
  rw [Column.step_eq]
  decide +kernel
end Fine2
namespace Fine1
noncomputable def law : Rows := Packed.Fine1law
noncomputable def base : Rows := Packed.Fine1base
run_cmd stages 3 7 79 12 (Packed.expand 0 384 8 Packed.Fine1lawinput) (Packed.expand 0 384 8 Packed.Fine1baseinput)
theorem initOK : same (cells 3 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 3 7 79 law v0) v1 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m2 : same (Stripe.step 3 7 79 law v1) v2 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m3 : same (Stripe.step 3 7 79 law v2) v3 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m4 : same (Stripe.step 3 7 79 law v3) v4 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m5 : same (Stripe.step 3 7 79 law v4) v5 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m6 : same (Stripe.step 3 7 79 law v5) v6 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m7 : same (Stripe.step 3 7 79 law v6) v7 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m8 : same (Stripe.step 3 7 79 law v7) v8 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m9 : same (Stripe.step 3 7 79 law v8) v9 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m10 : same (Stripe.step 3 7 79 law v9) v10 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m11 : same (Stripe.step 3 7 79 law v10) v11 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m12 : same (Stripe.step 3 7 79 law v11) v12 = true := by
  rw [Column.step_eq]
  decide +kernel
end Fine1
namespace Fine0
noncomputable def law : Rows := Packed.Fine0law
noncomputable def base : Rows := Packed.Fine0base
run_cmd stages 3 7 79 12 (Packed.expand 0 384 8 Packed.Fine0lawinput) (Packed.expand 0 384 8 Packed.Fine0baseinput)
theorem initOK : same (cells 3 7 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 3 7 79 law v0) v1 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m2 : same (Stripe.step 3 7 79 law v1) v2 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m3 : same (Stripe.step 3 7 79 law v2) v3 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m4 : same (Stripe.step 3 7 79 law v3) v4 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m5 : same (Stripe.step 3 7 79 law v4) v5 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m6 : same (Stripe.step 3 7 79 law v5) v6 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m7 : same (Stripe.step 3 7 79 law v6) v7 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m8 : same (Stripe.step 3 7 79 law v7) v8 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m9 : same (Stripe.step 3 7 79 law v8) v9 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m10 : same (Stripe.step 3 7 79 law v9) v10 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m11 : same (Stripe.step 3 7 79 law v10) v11 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m12 : same (Stripe.step 3 7 79 law v11) v12 = true := by
  rw [Column.step_eq]
  decide +kernel
end Fine0
namespace Fork2
noncomputable def law : Rows := Packed.Fork2law
noncomputable def base : Rows := Packed.Fork2base
run_cmd stages 3 5 28 11 (Packed.expand 0 384 8 Packed.Fork2lawinput) (Packed.expand 0 384 8 Packed.Fork2baseinput)
theorem initOK : same (cells 3 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 3 5 28 law v0) v1 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m2 : same (Stripe.step 3 5 28 law v1) v2 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m3 : same (Stripe.step 3 5 28 law v2) v3 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m4 : same (Stripe.step 3 5 28 law v3) v4 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m5 : same (Stripe.step 3 5 28 law v4) v5 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m6 : same (Stripe.step 3 5 28 law v5) v6 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m7 : same (Stripe.step 3 5 28 law v6) v7 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m8 : same (Stripe.step 3 5 28 law v7) v8 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m9 : same (Stripe.step 3 5 28 law v8) v9 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m10 : same (Stripe.step 3 5 28 law v9) v10 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m11 : same (Stripe.step 3 5 28 law v10) v11 = true := by
  rw [Column.step_eq]
  decide +kernel
end Fork2
namespace Fork0
noncomputable def law : Rows := Packed.Fork0law
noncomputable def base : Rows := Packed.Fork0base
run_cmd stages 3 5 28 11 (Packed.expand 0 384 8 Packed.Fork0lawinput) (Packed.expand 0 384 8 Packed.Fork0baseinput)
theorem initOK : same (cells 3 5 fun a b _ => atH base a b 0) v0 = true := by decide +kernel
theorem m1 : same (Stripe.step 3 5 28 law v0) v1 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m2 : same (Stripe.step 3 5 28 law v1) v2 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m3 : same (Stripe.step 3 5 28 law v2) v3 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m4 : same (Stripe.step 3 5 28 law v3) v4 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m5 : same (Stripe.step 3 5 28 law v4) v5 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m6 : same (Stripe.step 3 5 28 law v5) v6 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m7 : same (Stripe.step 3 5 28 law v6) v7 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m8 : same (Stripe.step 3 5 28 law v7) v8 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m9 : same (Stripe.step 3 5 28 law v8) v9 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m10 : same (Stripe.step 3 5 28 law v9) v10 = true := by
  rw [Column.step_eq]
  decide +kernel
theorem m11 : same (Stripe.step 3 5 28 law v10) v11 = true := by
  rw [Column.step_eq]
  decide +kernel
end Fork0
namespace Fine2
noncomputable def a0 : Rows := Stripe.Fine2a0
noncomputable def a1 : Rows := Stripe.Fine2a1
noncomputable def a2 : Rows := Stripe.Fine2a2
noncomputable def a3 : Rows := Stripe.Fine2a3
noncomputable def val2 := collapse 3 79 (startFast 3 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 3 79 (startFast 3 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 3 79 (startFast 3 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine2
namespace Fine0
noncomputable def a0 : Rows := Stripe.Fine0a0
noncomputable def a1 : Rows := Stripe.Fine0a1
noncomputable def a2 : Rows := Stripe.Fine0a2
noncomputable def a3 : Rows := Stripe.Fine0a3
noncomputable def val2 := collapse 3 79 (startFast 3 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 3 79 (startFast 3 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 3 79 (startFast 3 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine0
namespace Fine1
noncomputable def a0 : Rows := Stripe.Fine1a0
noncomputable def a1 : Rows := Stripe.Fine1a1
noncomputable def a2 : Rows := Stripe.Fine1a2
noncomputable def a3 : Rows := Stripe.Fine1a3
noncomputable def val2 := collapse 3 79 (startFast 3 7 (mask 79) 1 1 30 32 v12 a0 a3 a3)
noncomputable def val1 := collapse 3 79 (startFast 3 7 (mask 79) 2 0 30 32 v12 a0 a3 a3)
noncomputable def val0 := collapse 3 79 (startFast 3 7 (mask 79) 4 0 28 32 v12 a0 a1 a2)
end Fine1
namespace Fork2
noncomputable def a0 : Rows := Stripe.Fork2a0
noncomputable def a1 : Rows := Stripe.Fork2a1
noncomputable def a2 : Rows := Stripe.Fork2a2
noncomputable def a3 : Rows := Stripe.Fork2a3
noncomputable def val2 := collapse 3 28 (startFast 3 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 3 28 (startFast 3 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 3 28 (startFast 3 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork2
namespace Fork0
noncomputable def a0 : Rows := Stripe.Fork0a0
noncomputable def a1 : Rows := Stripe.Fork0a1
noncomputable def a2 : Rows := Stripe.Fork0a2
noncomputable def a3 : Rows := Stripe.Fork0a3
noncomputable def val2 := collapse 3 28 (startFast 3 5 (mask 28) 1 1 30 32 v11 a0 a3 a3)
noncomputable def val1 := collapse 3 28 (startFast 3 5 (mask 28) 2 0 30 32 v11 a0 a3 a3)
noncomputable def val0 := collapse 3 28 (startFast 3 5 (mask 28) 4 0 28 32 v11 a0 a1 a2)
end Fork0
theorem bothpoint2 : (verifyFine Fine2.val2 2 r2q3bins && verifyFine Fine2.val1 2 r1q3bins) = true := by
  simp only [Fine2.val2, Fine2.val1, Fine2.a3, Column.startRows_eq,
    Column.tableFine2a3_eq]
  decide +kernel
theorem point22 : verifyFine Fine2.val2 2 r2q3bins = true := (Bool.and_eq_true_iff.mp bothpoint2).1
theorem point12 : verifyFine Fine2.val1 2 r1q3bins = true := (Bool.and_eq_true_iff.mp bothpoint2).2

theorem bothpoint0 : (verifyFine Fine0.val2 0 r2q3bins && verifyFine Fine0.val1 0 r1q3bins) = true := by
  simp only [Fine0.val2, Fine0.val1, Fine0.a3, Column.startRows_eq,
    Column.tableFine0a3_eq]
  decide +kernel
theorem point20 : verifyFine Fine0.val2 0 r2q3bins = true := (Bool.and_eq_true_iff.mp bothpoint0).1
theorem point10 : verifyFine Fine0.val1 0 r1q3bins = true := (Bool.and_eq_true_iff.mp bothpoint0).2

theorem bothpoint1 : (verifyFine Fine1.val2 1 r2q3bins && verifyFine Fine1.val1 1 r1q3bins) = true := by
  simp only [Fine1.val2, Fine1.val1, Fine1.a3, Column.startRows_eq,
    Column.tableFine1a3_eq]
  decide +kernel
theorem point21 : verifyFine Fine1.val2 1 r2q3bins = true := (Bool.and_eq_true_iff.mp bothpoint1).1
theorem point11 : verifyFine Fine1.val1 1 r1q3bins = true := (Bool.and_eq_true_iff.mp bothpoint1).2

theorem bothfork : (verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] r2q3loss0 && verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] r1q3loss0) = true := by
  simp only [Fork0.val2, Fork2.val2, Fork0.val1, Fork2.val1, Fork0.a3, Fork2.a3, Column.startRows_eq,
    Column.tableFork0a3_eq, Column.tableFork2a3_eq]
  decide +kernel
theorem fork2 : verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] r2q3loss0 = true := (Bool.and_eq_true_iff.mp bothfork).1
theorem fork1 : verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] r1q3loss0 = true := (Bool.and_eq_true_iff.mp bothfork).2





theorem point02 : verifyFine Fine2.val0 2 r0q3bins = true := by
  simp only [Fine2.val0, Fine2.a1, Fine2.a2, Column.startRows_eq,
    Column.tableFine2a1_eq, Column.tableFine2a2_eq]
  decide +kernel
theorem point00 : verifyFine Fine0.val0 0 r0q3bins = true := by
  simp only [Fine0.val0, Fine0.a1, Fine0.a2, Column.startRows_eq,
    Column.tableFine0a1_eq, Column.tableFine0a2_eq]
  decide +kernel
theorem point01 : verifyFine Fine1.val0 1 r0q3bins = true := by
  simp only [Fine1.val0, Fine1.a1, Fine1.a2, Column.startRows_eq,
    Column.tableFine1a1_eq, Column.tableFine1a2_eq]
  decide +kernel
theorem fork0 : verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] r0q3loss0 = true := by
  simp only [Fork0.val0, Fork2.val0, Fork0.a1, Fork0.a2, Fork2.a1, Fork2.a2, Column.startRows_eq,
    Column.tableFork0a1_eq, Column.tableFork0a2_eq, Column.tableFork2a1_eq, Column.tableFork2a2_eq]
  decide +kernel
open Flow Clip
namespace R2U64K1
open Pair54.Fold.R2U64K1
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U64K1
namespace R2U64K0
open Pair54.Fold.R2U64K0
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U64K0
def R2U64part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,19,16,14,13,13,14,14,2,15,15,16,17,1,1,18,19,20,20,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51],[0,0,0,0,26,21,20,17,16,14,3,10,10,10,11,3,3,12,13,13,14,2,2,15,16,17,17,1,18,19,19,20,21,21,22,0,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56],[0,0,0,1,2,3,4,5,6,6,5,7,7,8,4,9,9,10,11,11,3,12,13,13,14,2,15,16,16,17,1,18,18,19,20,21,21,22,0,23,23,24,25,26,26,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,50,50,51,52,53,54],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U64bill := fuse 3 7 R2U64K1.direct R2U64K0.direct Fine2.v12 Fine0.v12 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152 62165404551223330269422781018352605012557018849668464680057997111644937126566671941632 30 R2U64part
namespace R3U64K1
open Pair54.Fold.R3U64K1
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U64K1
namespace R3U64K0
open Pair54.Fold.R3U64K0
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U64K0
def R3U64part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,9,0,10,10,11,12,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,51,52],[0,0,0,0,12,8,7,1,6,7,7,8,8,9,0,0,10,11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56,57,58],[0,0,0,1,2,2,2,3,4,4,5,1,1,6,7,8,8,9,0,0,10,11,12,12,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U64bill := fuse 3 5 R3U64K1.direct R3U64K0.direct Fine2.v11 Fine0.v11 1142536147705752970616183692742273993434121311286656228457457644133471910960834012108495163948909199360000000 255687645778684280911248834681214608561531824832184234774370731687576406657372531353190400000 1 R3U64part
namespace R2U32K1
open Pair54.Fold.R2U32K1
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U32K1
namespace R2U32K0
open Pair54.Fold.R2U32K0
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U32K0
def R2U32part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,20,17,2,13,14,14,2,15,16,16,17,18,18,1,19,20,20,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,45,46,47,48,49,49,50,51,52],[0,0,0,0,26,22,20,17,17,2,12,11,11,11,3,3,12,13,13,14,2,2,15,16,16,17,18,1,1,19,20,21,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,55,55,56],[0,0,0,1,2,3,4,5,6,7,7,5,8,8,4,9,10,10,11,3,3,12,13,14,14,2,15,16,17,17,18,1,19,19,20,21,22,22,0,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,47,47,48,49,50,51,51,52,53,54],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U32bill := fuse 3 7 R2U32K1.direct R2U32K0.direct Fine2.v12 Fine0.v12 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704 15 R2U32part
namespace R3U32K1
open Pair54.Fold.R3U32K1
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U32K1
namespace R3U32K0
open Pair54.Fold.R3U32K0
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U32K0
def R3U32part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,21,21,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,33,34,35,36,37,37,38,39,40,41,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52],[0,0,0,0,13,8,7,6,6,7,7,8,9,9,0,10,10,11,12,12,13,14,14,15,16,16,17,18,19,19,20,21,22,22,23,24,24,25,26,27,27,28,29,30,30,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55,56,57,58],[0,0,0,1,2,2,2,3,4,4,5,1,1,6,7,7,8,9,0,0,10,11,12,12,13,14,15,15,16,17,18,18,19,20,21,22,22,23,24,25,25,26,27,28,28,29,30,31,32,32,33,34,35,35,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,49,50,51,52,52,53,54,55,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U32bill := fuse 3 5 R3U32K1.direct R3U32K0.direct Fine2.v11 Fine0.v11 142817018463219121327022961592784249179265163910832028557182205516683988870104251513561895493613649920000000 31960955722335535113906104335151826070191478104023029346796341460947050832171566419148800000 1 R3U32part
namespace R2U16K1
open Pair54.Fold.R2U16K1
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U16K1
namespace R2U16K0
open Pair54.Fold.R2U16K0
noncomputable def direct := finish 3 7 (layer 3 7 env gs tags arms)
end R2U16K0
def R2U16part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,15,13,12,12,13,13,2,14,15,15,16,17,17,1,18,19,19,20,21,22,22,0,23,24,24,25,26,27,27,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,41,41,42,43,44,45,45,46,47,48,48,49,50],[0,0,0,0,27,22,21,17,17,14,12,3,3,3,11,11,12,12,13,2,2,14,15,15,16,17,17,1,18,18,19,20,21,21,22,0,0,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,38,38,39,40,41,42,42,43,44,45,46,46,47,48,49,50,50,51,52,53,54,54,55],[0,0,0,1,2,3,4,5,6,6,5,5,7,8,8,4,9,10,10,3,11,12,12,13,2,14,14,15,16,17,17,1,18,19,19,20,21,22,22,0,23,24,24,25,26,27,28,28,29,30,31,31,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R2U16bill := fuse 3 7 R2U16K1.direct R2U16K0.direct Fine2.v12 Fine0.v12 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768 971334446112864535459730953411759453321203419526069760625906204869452142602604249088 7 R2U16part
namespace R3U16K1
open Pair54.Fold.R3U16K1
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U16K1
namespace R3U16K0
open Pair54.Fold.R3U16K0
noncomputable def direct := finish 3 5 (lastStep 3 (layer 3 4 env gs tags arms) last coef)
end R3U16K0
def R3U16part : Rows := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,10,0,10,10,11,12,12,13,14,15,15,16,17,17,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,33,33,34,35,36,36,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53],[0,0,0,0,13,9,8,6,7,7,8,9,9,0,10,10,11,11,12,13,13,14,15,15,16,17,18,18,19,20,20,21,22,23,23,24,25,26,26,27,28,29,29,30,31,32,32,33,34,35,35,36,37,38,39,39,40,41,42,43,43,44,45,46,47,47,48,49,50,51,52,52,53,54,55,56,56,57,58],[0,0,0,1,2,2,2,3,4,4,5,1,1,6,7,8,8,9,0,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,25,25,26,27,28,29,29,30,31,32,32,33,34,35,36,36,37,38,39,40,40,41,42,43,44,45,45,46,47,48,49,49,50,51,52,53,53,54,55,56],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
noncomputable def R3U16bill := fuse 3 5 R3U16K1.direct R3U16K0.direct Fine2.v11 Fine0.v11 17852127307902390165877870199098031147408145488854003569647775689585498608763031439195236936701706240000000 3995119465291941889238263041893978258773934763002878668349542682618381354021445802393600000 1 R3U16part

-- Keep the expanded suffix rows common to all three routes at each depth.
private theorem losses2 :
    (equalCells R2U64bill r2q3loss1 &&
     equalCells R2U32bill r1q3loss1 &&
     equalCells R2U16bill r0q3loss1) = true := by
  simp only [R2U64bill, R2U32bill, R2U16bill, Column.fuse_eq,
    R2U64K0.direct, R2U64K1.direct, R2U32K0.direct, R2U32K1.direct, R2U16K0.direct, R2U16K1.direct,
    Column.layerR2U64K0, Column.layerR2U64K1, Column.layerR2U32K0,
    Column.layerR2U32K1, Column.layerR2U16K0, Column.layerR2U16K1]
  decide +kernel
theorem R2U64loss : equalCells R2U64bill r2q3loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R2U32loss : equalCells R2U32bill r1q3loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R2U16loss : equalCells R2U16bill r0q3loss1 = true := by
  have h := losses2
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem losses3 :
    (equalCells R3U64bill r2q3loss2 &&
     equalCells R3U32bill r1q3loss2 &&
     equalCells R3U16bill r0q3loss2) = true := by
  simp only [R3U64bill, R3U32bill, R3U16bill, Column.fuse_eq,
    R3U64K0.direct, R3U64K1.direct, R3U32K0.direct, R3U32K1.direct, R3U16K0.direct, R3U16K1.direct,
    Column.layerR3U64K0, Column.layerR3U64K1, Column.layerR3U32K0,
    Column.layerR3U32K1, Column.layerR3U16K0, Column.layerR3U16K1, Column.finalRows_eq]
  decide +kernel
theorem R3U64loss : equalCells R3U64bill r2q3loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.1
theorem R3U32loss : equalCells R3U32bill r1q3loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.1.2
theorem R3U16loss : equalCells R3U16bill r0q3loss2 = true := by
  have h := losses3
  simp only [Bool.and_eq_true] at h
  exact h.2
end Pair54.Stripe.Q3
