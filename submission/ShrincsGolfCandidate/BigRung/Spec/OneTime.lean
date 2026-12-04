/-
SPEC-B: the trace calculus of the programs, and one-time keys (`big/SPEC.md` 4.1).

Calculus. Under one fixed hash function a program has a value (`evalWithAnswerFn`) and a list of oracle
inputs asked in order (`qtrace`, the skeleton's `queryTrace`, same definition). This section proves how
both behave under `bind`, `mapM` and the chain walk, and a locality principle: two hash functions that
agree on the inputs a program asks give the same value and the same trace (`eval_congr`). Tag facts
(`TagsIn`) say which classes a program asks; block bounds (`BlocksLe`) bound its compressions.
-/
import ShrincsGolfCandidate.BigRung.Spec.Chains

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-! ## Calculus -/

section Calculus

/-- The oracle inputs a program asks, in order, under one hash function (the skeleton's `queryTrace`). -/
def qtrace {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (hash q)) prog

/-- Value of a program under one hash function. -/
abbrev eval {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : α := evalWithAnswerFn hash prog

/-- Compressions of the inputs a program asks. -/
def blocks {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : ℕ :=
  ((qtrace hash prog).map Query.blocks).sum

variable {α β γ : Type} (hash : Hash)

@[simp] theorem qtrace_pure (a : α) : qtrace hash (pure a : Prog α) = [] := rfl

@[simp] theorem qtrace_ask_bind (q : Query) (k : BitVec 256 → Prog α) :
    qtrace hash (ask q >>= k) = q :: qtrace hash (k (hash q)) := rfl

@[simp] theorem eval_ask (q : Query) : eval hash (ask q) = hash q := by
  simp only [eval, ask]; rfl

@[simp] theorem qtrace_ask (q : Query) : qtrace hash (ask q) = [q] := rfl

theorem eval_ask_bind (q : Query) (k : BitVec 256 → Prog α) :
    eval hash (ask q >>= k) = eval hash (k (hash q)) := by
  rw [eval, evalWithAnswerFn_bind]; rfl

@[simp] theorem qtrace_bind (p : Prog α) (k : α → Prog β) :
    qtrace hash (p >>= k) = qtrace hash p ++ qtrace hash (k (eval hash p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q f ih =>
    rw [bind_assoc]
    change qtrace hash (ask q >>= fun u => f u >>= k) = _
    rw [qtrace_ask_bind, ih]
    change _ = qtrace hash (ask q >>= f) ++ _
    rw [qtrace_ask_bind, List.cons_append]
    congr 2

@[simp] theorem eval_bind (p : Prog α) (k : α → Prog β) :
    eval hash (p >>= k) = eval hash (k (eval hash p)) := evalWithAnswerFn_bind _ _ _

@[simp] theorem eval_pure (a : α) : eval hash (pure a : Prog α) = a := rfl

@[simp] theorem eval_map (p : Prog α) (f : α → β) : eval hash (f <$> p) = f (eval hash p) := by
  rw [map_eq_bind_pure_comp, eval_bind]; rfl

@[simp] theorem qtrace_map (p : Prog α) (f : α → β) : qtrace hash (f <$> p) = qtrace hash p := by
  rw [map_eq_bind_pure_comp, qtrace_bind]; simp

@[simp] theorem eval_mapM (f : β → Prog γ) (l : List β) :
    eval hash (l.mapM f) = l.map fun x => eval hash (f x) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.mapM_cons, ih]

@[simp] theorem qtrace_mapM (f : β → Prog γ) (l : List β) :
    qtrace hash (l.mapM f) = (l.map fun x => qtrace hash (f x)).flatten := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem blocks_bind (p : Prog α) (k : α → Prog β) :
    blocks hash (p >>= k) = blocks hash p + blocks hash (k (eval hash p)) := by
  simp [blocks]

@[simp] theorem blocks_pure (a : α) : blocks hash (pure a : Prog α) = 0 := rfl

theorem blocks_mapM (f : β → Prog γ) (l : List β) :
    blocks hash (l.mapM f) = (l.map fun x => blocks hash (f x)).sum := by
  simp only [blocks, qtrace_mapM, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- Two hash functions that agree on the inputs a program asks give it the same value and trace. -/
theorem eval_congr (hash' : Hash) (p : Prog α) (h : ∀ q ∈ qtrace hash p, hash q = hash' q) :
    eval hash p = eval hash' p ∧ qtrace hash p = qtrace hash' p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q f ih =>
    change eval hash (ask q >>= f) = eval hash' (ask q >>= f) ∧
      qtrace hash (ask q >>= f) = qtrace hash' (ask q >>= f)
    change ∀ q' ∈ qtrace hash (ask q >>= f), _ at h
    rw [qtrace_ask_bind] at h
    have hq : hash q = hash' q := h q (List.mem_cons_self ..)
    have := ih (hash q) (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [eval_ask_bind, eval_ask_bind, qtrace_ask_bind, qtrace_ask_bind, ← hq]
    exact ⟨this.1, by rw [this.2]⟩

/-! ### Tags -/

/-- Every input the program may ask (under any hash function) has a tag in `T`. -/
def TagsIn (T : ℕ → Prop) (p : Prog α) : Prop := ∀ hash q, q ∈ qtrace hash p → T (tagOf q)

theorem TagsIn.pure (T : ℕ → Prop) (a : α) : TagsIn T (pure a : Prog α) := by
  intro _ _ h; simp at h

theorem TagsIn.ask {T : ℕ → Prop} {q : Query} (h : T (tagOf q)) : TagsIn T (ask q) := by
  intro _ q' hq; simp at hq; subst hq; exact h

theorem TagsIn.bind {T : ℕ → Prop} {p : Prog α} {k : α → Prog β} (hp : TagsIn T p)
    (hk : ∀ a, TagsIn T (k a)) : TagsIn T (p >>= k) := by
  intro hash q h
  rw [qtrace_bind, List.mem_append] at h
  rcases h with h | h
  · exact hp hash q h
  · exact hk _ hash q h

theorem TagsIn.map {T : ℕ → Prop} {p : Prog α} (f : α → β) (hp : TagsIn T p) : TagsIn T (f <$> p) := by
  intro hash q h; rw [qtrace_map] at h; exact hp hash q h

theorem TagsIn.mapM {T : ℕ → Prop} {f : β → Prog γ} (l : List β) (hf : ∀ x ∈ l, TagsIn T (f x)) :
    TagsIn T (l.mapM f) := by
  intro hash q h
  rw [qtrace_mapM, List.mem_flatten] at h
  obtain ⟨t, ht, hq⟩ := h
  rw [List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact hf x hx hash q hq

theorem TagsIn.mono {T T' : ℕ → Prop} {p : Prog α} (h : TagsIn T p) (hT : ∀ t, T t → T' t) :
    TagsIn T' p := fun hash q hq => hT _ (h hash q hq)

theorem tagOf_leQuery (k x : ℕ) : tagOf (leQuery k x) = x % 256 := by
  unfold tagOf leQuery
  simp only [BitVec.toNat_ofNat]
  apply Nat.mod_mod_of_dvd
  have : (2 : ℕ) ^ 8 ∣ 2 ^ (8 * (64 * (k + 1))) := Nat.pow_dvd_pow 2 (by omega)
  simpa using this

theorem mod256_add (w0 y : ℕ) (k : ℕ) (hk : 8 ≤ k) : (w0 + 2 ^ k * y) % 256 = w0 % 256 := by
  have : 2 ^ k * y = 256 * (2 ^ (k - 8) * y) := by
    rw [← mul_assoc, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
  rw [this, Nat.add_mul_mod_self_left]

theorem wordAH_mod (tag i e g : ℕ) (ht : tag < 256) : wordAH tag i e g % 256 = tag := by
  unfold wordAH; omega

theorem wordAF_mod (tag gc u idx : ℕ) (ht : tag < 256) : wordAF tag gc u idx % 256 = tag := by
  unfold wordAF; omega

theorem tagOf_seedQuery (w0 c : ℕ) (sk : SecretKey) : tagOf (seedQuery w0 c sk) = w0 % 256 := by
  unfold seedQuery; rw [tagOf_leQuery, add_assoc,
    show 2 ^ 64 * c + 2 ^ 128 * sk.toNat = 2 ^ 64 * (c + 2 ^ 64 * sk.toNat) by ring,
    mod256_add _ _ 64 (by norm_num)]

theorem tagOf_stepQuery (w0 c p : ℕ) (v : BitVec 129) : tagOf (stepQuery w0 c p v) = w0 % 256 := by
  unfold stepQuery; rw [tagOf_leQuery, add_assoc,
    show 2 ^ 64 * wordCW c p + 2 ^ 128 * v.toNat = 2 ^ 64 * (wordCW c p + 2 ^ 64 * v.toNat) by ring,
    mod256_add _ _ 64 (by norm_num)]

theorem tagOf_packQuery (w0 : ℕ) (vs : List (BitVec 129)) : tagOf (packQuery w0 vs) = w0 % 256 := by
  unfold packQuery; rw [tagOf_leQuery, mod256_add _ _ 64 (by norm_num)]

theorem tagOf_nodeQuery (w0 : ℕ) (l r : BitVec 128) : tagOf (nodeQuery w0 l r) = w0 % 256 := by
  unfold nodeQuery; rw [tagOf_leQuery, add_assoc,
    show 2 ^ 64 * l.toNat + 2 ^ 192 * r.toNat = 2 ^ 64 * (l.toNat + 2 ^ 128 * r.toNat) by ring,
    mod256_add _ _ 64 (by norm_num)]

theorem tagOf_rootsQuery (w0 : ℕ) (rs : List (BitVec 128)) : tagOf (rootsQuery w0 rs) = w0 % 256 := by
  unfold rootsQuery; rw [tagOf_leQuery, mod256_add _ _ 64 (by norm_num)]

/-! ### Blocks -/

/-- Under every hash function the program asks at most `n` blocks. -/
def BlocksLe (p : Prog α) (n : ℕ) : Prop := ∀ hash, blocks hash p ≤ n

theorem BlocksLe.pure (a : α) (n : ℕ) : BlocksLe (pure a : Prog α) n := fun _ => by simp

theorem BlocksLe.ask (q : Query) : BlocksLe (ask q) q.blocks := fun _ => by simp [blocks]

theorem BlocksLe.bind {p : Prog α} {k : α → Prog β} {a b : ℕ} (hp : BlocksLe p a)
    (hk : ∀ x, BlocksLe (k x) b) : BlocksLe (p >>= k) (a + b) := fun hash => by
  rw [blocks_bind]; exact Nat.add_le_add (hp hash) (hk _ hash)

theorem BlocksLe.mono {p : Prog α} {a b : ℕ} (hp : BlocksLe p a) (h : a ≤ b) : BlocksLe p b :=
  fun hash => (hp hash).trans h

theorem BlocksLe.map {p : Prog α} {a : ℕ} (f : α → β) (hp : BlocksLe p a) : BlocksLe (f <$> p) a :=
  fun hash => by simpa [blocks] using hp hash

theorem BlocksLe.mapM {f : β → Prog γ} (l : List β) (c : β → ℕ) (hf : ∀ x ∈ l, BlocksLe (f x) (c x)) :
    BlocksLe (l.mapM f) (l.map c).sum := fun hash => by
  rw [blocks_mapM]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hf x (List.mem_cons_self ..) hash)
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

theorem BlocksLe.mapM_const {f : β → Prog γ} (l : List β) (c : ℕ) (hf : ∀ x ∈ l, BlocksLe (f x) c) :
    BlocksLe (l.mapM f) (l.length * c) := by
  have := BlocksLe.mapM l (fun _ => c) hf
  simpa [List.sum_replicate, List.map_const'] using this

end Calculus

/-! ## One-time keys (`big/SPEC.md` 4.1, 9.1) -/

/-- One-time key `q` of layer `i` (parameters `L`): its public key `opk(i, q)` and, when digits are given,
the recorded values `C_c[w_{i,c} - 1 - x_c]` (the one-time signature). Calls, as `_ots_key`: for each
chain in order its seed and its steps, then the OPK compression. -/
def otsKey (L : LayerP) (sk : SecretKey) (i q : ℕ) (digits : Option (List ℕ)) :
    Prog (BitVec 128 × List (BitVec 129)) := do
  let cs ← (List.range L.l).mapM fun c =>
    chain (wordAH 1 i 0 q) (wordAH 2 i 0 q) c sk (L.radix c) (digits.map fun x => x.getD c 0)
  let a ← ask (packQuery (wordAH 3 i 0 q) (cs.map Prod.fst))
  pure (T128 a, cs.filterMap Prod.snd)

end ShrincsGolfCandidate.BigRung.Spec
