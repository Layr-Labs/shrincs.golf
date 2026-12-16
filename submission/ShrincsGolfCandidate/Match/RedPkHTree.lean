-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.Bind2

/-!
# Chosen nodes by height and index (`PkHTree.lean`)

For complete FTS trees, relate each indexed node to its children and
show that the saved path contains the siblings and nonces the signer opens.
-/

namespace ShrincsGolfCandidate.S2769.PkH

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red

/-! ### Shapes -/

def Fits : Tr → VT → Prop
  | .tip _, .low _ _ _ => True
  | .join _ _ tl tr, .up _ x y _ => Fits tl x ∧ Fits tr y
  | _, _ => False

theorem fits_good {h : Hash} {c : Ctx} : ∀ {t : Tr} {k i : Nat} {x : VT}, x.Good h c t k i → Fits t x
  | .tip _, _, _, .low _ _ _, _ => trivial
  | .join _ _ _ _, _, _, .up _ _ _ _, g => ⟨fits_good g.2.2.1, fits_good g.2.2.2⟩
  | .tip _, _, _, .up _ _ _ _, g => g.elim
  | .join _ _ _ _, _, _, .low _ _ _, g => g.elim

def FitsPair : Tr → VT × VT → Prop
  | .join _ _ tl tr, p => Fits tl p.1 ∧ Fits tr p.2
  | .tip _, _ => False
theorem fitsPair_good {h : Hash} {c : Ctx} {t : Tr} {k : Nat} {p : VT × VT} (g : PairGood h c t k p) : FitsPair t p := by
  cases t with
  | tip => exact g.elim
  | join => exact ⟨fits_good g.2.1, fits_good g.2.2⟩

/-! ### Routes -/

def kid (b : Bool) : VT → Option VT
  | .up _ l r _ => some (if b then r else l)
  | .low _ _ _ => none
def nonceOf : VT → Nat
  | .low _ n _ => n
  | .up _ _ _ _ => 0

theorem route_succ (n i : Nat) : route (n + 1) i = route n (i / 2) ++ [i.testBit 0] := by
  unfold route
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse, List.map_map, List.map_singleton]
  congr 1
  exact List.map_congr_left fun j _ => by rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.testBit_succ]

theorem sub_snoc (b : Bool) : ∀ (x : VT) (bs : List Bool), Red.VT.sub x (bs ++ [b]) = (Red.VT.sub x bs).bind (kid b)
  | .low _ _ _, [] => rfl
  | .up _ _ _ _, [] => by simp [Red.VT.sub, kid]
  | .low _ _ _, _ :: _ => rfl
  | .up _ l r _, a :: bs => by
    rw [List.cons_append, Red.VT.sub, Red.VT.sub]; exact sub_snoc b _ bs

/-- A node is a child of the node above it. -/
theorem sub_step {H : Nat} (p : VT × VT) {k i : Nat} (hk : k + 1 < H) : subAt H p k i = (subAt H p (k + 1) (i / 2)).bind (kid (i.testBit 0)) := by
  obtain ⟨n, hn⟩ : ∃ n, H - (k + 1) = n + 1 := ⟨H - (k + 1) - 1, by omega⟩
  unfold subAt
  rw [show H - k = H - (k + 1) + 1 by omega, route_succ, hn]
  rcases hr : route (n + 1) (i / 2) with _ | ⟨a, bs⟩
  · have := congrArg List.length hr; simp [route] at this
  · exact sub_snoc _ _ bs

theorem sub_top {H : Nat} (p : VT × VT) {k i : Nat} (hk : k + 1 = H) : subAt H p k i = some (if i.testBit 0 then p.2 else p.1) := by
  unfold subAt
  rw [show H - k = 0 + 1 by omega, route_succ, show route 0 (i / 2) = [] from rfl]; simp [Red.VT.sub]

theorem bit_two (i : Nat) : (2 * i).testBit 0 = false ∧ (2 * i + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

/-- The children of node `(k + 1, i)`. -/
theorem sub_child {H : Nat} {p : VT × VT} {k i : Nat} {v m : Node} {l r : VT} (hk : k + 1 < H) (e : subAt H p (k + 1) i = some (.up v l r m)) :
    subAt H p k (2 * i) = some l ∧ subAt H p k (2 * i + 1) = some r := by
  rw [sub_step p hk, sub_step p hk, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, e, (bit_two i).1, (bit_two i).2]
  exact ⟨rfl, rfl⟩

/-! ### The path that a signature opens -/

theorem path_snoc (b : Bool) : ∀ (x : VT) (bs : List Bool) {v m : Node} {l r : VT}, Red.VT.sub x bs = some (.up v l r m) →
    x.path (bs ++ [b]) = ((if b then l else r).val :: (x.path bs).1, nonceOf (if b then r else l))
  | .up _ l r _, [], _, _, _, _, e => by
    cases e
    cases b
    · cases l <;> rfl
    · cases r <;> rfl
  | .low _ _ _, [], _, _, _, _, e => by cases e
  | .low _ _ _, _ :: _, _, _, _, _, e => by cases e
  | .up _ l r _, a :: bs, _, _, _, _, e => by
    have := path_snoc b (if a then r else l) bs e
    rw [List.cons_append, VT.path, this]; rfl

/-- Value and nonce of node `(k, i)`. -/
def valAt (H : Nat) (p : VT × VT) (k i : Nat) : Node := ((subAt H p k i).map VT.val).getD 0
def nonAt (H : Nat) (p : VT × VT) (k i : Nat) : Nat := ((subAt H p k i).map nonceOf).getD 0

theorem xor_testBit (i : Nat) : (i ^^^ 1) / 2 = i / 2 ∧ (i ^^^ 1).testBit 0 = !i.testBit 0 := by
  rw [S2795.Red.sib_eq, Nat.testBit_zero, Nat.testBit_zero]
  split_ifs with h
  · exact ⟨by omega, by simp [h, Nat.add_mod]⟩
  · exact ⟨by omega, by rw [show (i - 1) % 2 = 0 by omega, show i % 2 = 1 by omega]; rfl⟩

theorem path_nil (x : VT) : x.path [] = ([], nonceOf x) := by cases x <;> rfl

/-- **The opened path**: siblings from node `(k, i)` up to the top pair, and the nonce. All nodes above `(k, i)` on the route have children. -/
theorem open_path {H : Nat} {p : VT × VT} : ∀ {m k i : Nat}, k + (m + 1) = H →
    (∀ j < m, ∃ v l r m, subAt H p (k + 1 + j) (i / 2 ^ (j + 1)) = some (.up v l r m)) →
    openPair p (route (m + 1) i) = ((List.range (m + 1)).map fun j => valAt H p (k + j) (i / 2 ^ j ^^^ 1), nonAt H p k i)
  | 0, k, i, hk, _ => by
    have e1 := sub_top p (i := i) hk
    have e2 := sub_top p (i := i ^^^ 1) hk
    rw [(xor_testBit i).2] at e2
    rw [route_succ, show route 0 (i / 2) = [] from rfl, List.nil_append, openPair, path_nil]
    change ([_], _) = ([valAt H p (k + 0) (i / 2 ^ 0 ^^^ 1)], _)
    rw [Nat.add_zero, pow_zero, Nat.div_one, valAt, nonAt, e1, e2]
    cases i.testBit 0 <;> rfl
  | m + 1, k, i, hk, hu => by
    obtain ⟨v, l, r, mid, e⟩ := hu 0 (by omega)
    rw [Nat.add_zero, Nat.zero_add, pow_one] at e
    have e2 : ∀ j, i / 2 / 2 ^ j = i / 2 ^ (j + 1) := fun j => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have ih := open_path (H := H) (m := m) (k := k + 1) (i := i / 2) (p := p) (by omega) fun j hj => by
      have := hu (j + 1) (by omega)
      rwa [← e2 (j + 1), show k + 1 + (j + 1) = k + 1 + 1 + j by omega] at this
    have s1 : subAt H p k i = _ := sub_step p (by omega)
    have s2 : subAt H p k (i ^^^ 1) = _ := sub_step p (by omega)
    rw [(xor_testBit i).1, (xor_testBit i).2, e] at s2
    rw [e] at s1
    have hr : route (m + 1 + 1) i = route (m + 1) (i / 2) ++ [i.testBit 0] := route_succ _ _
    rcases hb : route (m + 1) (i / 2) with _ | ⟨a, bs⟩
    · have := congrArg List.length hb; simp [route] at this
    have hs : Red.VT.sub (if a then p.2 else p.1) bs = some (.up v l r mid) := by
      have := e
      unfold subAt at this
      rwa [show H - (k + 1) = m + 1 by omega, hb] at this
    rw [hb] at ih hr
    rw [hr, List.cons_append, openPair, path_snoc _ _ _ hs]
    rw [openPair] at ih
    have ih1 := congrArg Prod.fst ih
    dsimp only at ih1 ⊢
    rw [List.cons_append, ih1, List.range_succ_eq_map (n := m + 1), List.map_cons, List.map_map]
    refine Prod.ext ?_ ?_
    · dsimp only
      refine congrArg₂ List.cons ?_ (List.map_congr_left fun j _ => ?_)
      · rw [Nat.add_zero, pow_zero, Nat.div_one, valAt, s2]; cases i.testBit 0 <;> rfl
      · rw [Function.comp_apply, e2, show k + 1 + j = k + Nat.succ j by omega]
    · dsimp only
      rw [nonAt, s1]; cases i.testBit 0 <;> rfl


/-- A few-time tree is complete down through the owner and half joins. -/
def Full : Nat → VT → Prop
  | 0, .low .. => True
  | k+1, .up _ l r _ => Full k l ∧ Full k r
  | _, _ => False

theorem full_shape (nd : Nat) : ∀ u d i x, Fits (shape 4 nd u d i) x → Full (u+3) x := by
  intro u
  induction u with
  | zero =>
    intro d i x e
    simp only [shape,if_true,ownerShape] at e
    cases x with
    | low => exact e.elim
    | up _ l r _ =>
      let q := Tr.join 1 (mQuarterCap d) (.tip (mNonce 4)) (.tip (mNonce 4))
      have quarter (y : VT) (h : Fits q y) : Full 1 y := by
        cases y with
        | low => exact h.elim
        | up _ a b _ =>
          constructor
          · cases a <;> exact h.1
          · cases b <;> exact h.2
      have half (y : VT) (h : Fits (.join 1 (mHalfCap d) q q) y) : Full 2 y := by
        cases y with
        | low => exact h.elim
        | up _ a b _ => exact ⟨quarter a h.1,quarter b h.2⟩
      exact ⟨half l e.1, half r e.2⟩
  | succ u ih =>
    intro d i x e
    rw [shape, if_neg (by simp)] at e
    cases x with
    | low => exact e.elim
    | up => exact ⟨ih _ _ _ e.1,ih _ _ _ e.2⟩

def Complete (H : Nat) (p : VT × VT) : Prop := Full (H-1) p.1 ∧ Full (H-1) p.2

theorem fts_complete {u : Nat} {p : VT × VT} (hu : 0 < u) (e : FitsPair (ftsShape u) p) :
    Complete (u+3) p := by
  obtain _|u := u
  · omega
  rw [ftsShape,shape,if_neg (by simp)] at e
  exact ⟨full_shape _ _ _ _ _ e.1,full_shape _ _ _ _ _ e.2⟩

theorem Complete.node {H : Nat} {p : VT × VT} (hp : Complete H p) :
    ∀ n k i : Nat, k+n+1 = H → ∃ x, subAt H p k i = some x ∧ Full k x
  | 0, k, i, hk => by
    refine ⟨_,sub_top p hk,?_⟩
    rw [show k = H-1 by omega]
    split <;> first | exact hp.1 | exact hp.2
  | n+1,k,i,hk => by
    obtain ⟨x,e,h⟩ := hp.node n (k+1) (i/2) (by omega)
    rw [sub_step p (by omega),e]
    cases x with
    | low => exact h.elim
    | up v a b m =>
      refine ⟨_,rfl,?_⟩
      split <;> first | exact h.1 | exact h.2

theorem Complete.up {H : Nat} {p : VT × VT} (hp : Complete H p) {k : Nat}
    (hk : k < H) (h0 : 0 < k) (i : Nat) :
    ∃ v l r m, subAt H p k i = some (.up v l r m) := by
  obtain _|k := k
  · omega
  obtain ⟨x,e,h⟩ := hp.node (H-k-2) (k+1) i (by omega)
  cases x with
  | low => exact h.elim
  | up => exact ⟨_,_,_,_,e⟩

theorem Complete.low {H : Nat} {p : VT × VT} (hp : Complete H p) (h0 : 0 < H) (i : Nat) :
    ∃ v n m, subAt H p 0 i = some (.low v n m) := by
  obtain ⟨x,e,h⟩ := hp.node (H-1) 0 i (by omega)
  cases x with
  | low => exact ⟨_,_,_,e⟩
  | up => exact h.elim

def saved (p : VT × VT) : List Bool → List Node
  | [] => []
  | b :: rest => (if b then p.2 else p.1).openings rest

def midAt (H : Nat) (p : VT × VT) (k i : Nat) : Node :=
  ((subAt H p k i).map VT.mid).getD 0

theorem saved_snoc (b : Bool) : ∀ (x : VT) (bs : List Bool) {v m : Node} {l r : VT},
    Red.VT.sub x bs = some (.up v l r m) →
    x.openings (bs ++ [b]) = (if b then l else r).mid :: x.openings bs
  | .up _ l r _, [], _, _, _, _, e => by
    cases e
    cases b
    · cases l <;> rfl
    · cases r <;> rfl
  | .low _ _ _, [], _, _, _, _, e => by cases e
  | .low _ _ _, _ :: _, _, _, _, _, e => by cases e
  | .up _ l r _, a :: bs, _, _, _, _, e => by
    have := saved_snoc b (if a then r else l) bs e
    rw [List.cons_append, VT.openings, this]; rfl

theorem Complete.save_step {H : Nat} {p : VT × VT} (hp : Complete H p) {k : Nat}
    (hk : k+1 < H) (i : Nat) :
    saved p (route (H-k) i) =
      midAt H p k (i ^^^ 1) :: saved p (route (H-(k+1)) (i/2)) := by
  obtain ⟨v,l,r,m,e⟩ := hp.up hk (by omega) (i/2)
  have s := sub_step p (i := i ^^^ 1) hk
  rw [(xor_testBit i).1,(xor_testBit i).2,e] at s
  rw [show H-k = H-(k+1)+1 by omega, route_succ, midAt, s]
  unfold subAt at e
  cases hb : route (H-(k+1)) (i/2) with
  | nil => have := congrArg List.length hb; simp [route] at this; omega
  | cons a bs =>
    rw [hb] at e
    rw [List.cons_append,saved,saved,saved_snoc _ _ _ e]
    cases i.testBit 0 <;> rfl

theorem eighth_route (u o q : Nat) (hq : q < 8) :
    route u o ++ route 3 q = route (u+3) (8*o+q) := by
  rw [route_succ (n := u+2), route_succ (n := u+1), route_succ (n := u),
    route_succ (n := 2), route_succ (n := 1), route_succ (n := 0)]
  rw [show (8*o+q)/2/2/2 = o by omega]
  simp only [show route 0 (q/2/2/2) = [] from rfl, List.nil_append, List.append_assoc,
    Nat.testBit_zero, show (8*o+q)%2 = q%2 by omega, show (8*o+q)/2%2 = q/2%2 by omega,
    show (8*o+q)/2/2%2 = q/2/2%2 by omega]

theorem Complete.path {u : Nat} {p : VT × VT} (hp : Complete (u+3) p)
    (o q : Nat) (_hq : q < 8) :
    openPair p (route (u+3) (8*o+q)) =
      ((List.range (u+3)).map fun j => valAt (u+3) p j ((8*o+q) / 2^j ^^^ 1), nonAt (u+3) p 0 (8*o+q)) := by
  simpa only [Nat.zero_add] using open_path (m := u+2) (k := 0) (i := 8*o+q)
    (H := u+3) (p := p) (by omega) (fun j hj => hp.up (by omega) (by omega) _)

theorem Complete.upper {u : Nat} {p : VT × VT} (hp : Complete (u+3) p)
    (o q : Nat) (hq : q < 8) :
    (openPair p (route (u+3) (8*o+q))).1.drop 3 =
      (List.range u).map fun j => valAt (u+3) p (j+3) (o / 2^j ^^^ 1) := by
  rw [hp.path o q hq]
  dsimp only
  rw [List.range_succ_eq_map, List.range_succ_eq_map (n := u+1), List.range_succ_eq_map (n := u), List.map_cons,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [show j.succ.succ.succ = j+3 from rfl,pow_add, Nat.mul_comm (2^j), ← Nat.div_div_eq_div_mul,
    show (8*o+q)/2^3 = o by omega]

end ShrincsGolfCandidate.S2769.PkH
