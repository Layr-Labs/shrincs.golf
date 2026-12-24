-- Modified 2026-12-18 by Kasimir for the paired reference program and signing floor.
import ShrincsGolfCandidate.Match.PairedProg
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.RedPkKFloor
set_option debug.skipKernelTC true

/-!
# Task J6, Deliverable 1: Signing hash-call floor (`J6Floor.lean`)

Every signing query (`PairedVerify.NewRow.signWithFuel fuel sk msg` for any `fuel`, hence `PairedVerify.NewRow.signIdeal sk msg`) starts by
computing the cached version of `htTreeM (skSeedOf sk) 3 0`, the exact same top tree that `keygenIdeal sk`
builds. Therefore every signing call costs at least `Q_KEYGEN = 380,688` raw hash calls for every
hash oracle `h`, by the exact `RedPkKFloor` pattern (`calls_htLeavesM_ge`, `floor_num`).
-/

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme
namespace Red

def pairedProgram : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdeal sk
  | .sign, (sk, msg) => PairedVerify.NewRow.signEncoded encodeSig sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> PairedVerify.verifyIdeal pk msg sig

end Red
end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 pairedProgram)
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)
open ShrincsGolfCandidate.S2795.Transfer

/-- Every `PairedVerify.NewRow.signWithFuel` call (for any `fuel`, secret key `sk`, message `msg`, and oracle `h`)
makes at least `Q_KEYGEN = 380,688` raw hash calls. -/
theorem calls_signWithFuel_ge (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (PairedVerify.NewRow.signWithFuel fuel sk msg) := by
  have he := congrArg (calls h) (Sparse.erase_tree (skSeedOf sk))
  rw [calls_map] at he
  rw [PairedVerify.NewRow.signWithFuel, calls_bind, he, htTreeM, calls_bind]
  exact floor_num.trans
    ((calls_htLeavesM_ge h _ 0).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-- `PairedVerify.NewRow.signIdeal` makes at least `Q_KEYGEN = 380,688` raw hash calls, for every hash oracle `h`. -/
theorem calls_signIdeal_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (PairedVerify.NewRow.signIdeal sk msg) :=
  calls_signWithFuel_ge h M_FTS sk msg

/-- Keygen in `pairedProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_keygen_ge (h : Hash) (sk : SecretKey) :
    Q_KEYGEN ≤ calls h (pairedProgram .keygen sk) := by
  change Q_KEYGEN ≤ calls h (some <$> keygenIdeal sk)
  rw [calls_map]
  exact calls_keygenIdeal_ge h sk

/-- Signing in `pairedProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_sign_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (pairedProgram .sign (sk, msg)) :=
  by
    change Q_KEYGEN ≤ calls h (PairedVerify.NewRow.signEncoded encodeSig sk msg)
    rw [PairedVerify.NewRow.signEncoded, calls_map]
    exact calls_signIdeal_ge h sk msg

/-! Each successful signing query has generated at least one tree at
each of layers 2, 1 and 0. A cache entry certifies the cumulative work
up to that layer, even when a later stage of its attempt failed. -/
namespace Paid
open S2769.Fold (row)
variable {α β : Type} {h : Hash} {u : ℕ}

def After (h : Hash) (u : ℕ) (p : OracleComp HashSpec α) (post : α → ℕ → Prop) : Prop :=
  post (evalWithAnswerFn h p) (u + calls h p)

theorem bind {p : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    {post : β → ℕ → Prop} {mid : α → ℕ → Prop} (hp : After h u p mid)
    (step : ∀ a v, mid a v → After h v (k a) post) : After h u (p >>= k) post := by
  rw [After, evalWithAnswerFn_bind, calls_bind, ← Nat.add_assoc]
  exact step _ _ hp

theorem skip {p : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    {post : β → ℕ → Prop} (step : ∀ a v, u ≤ v → After h v (k a) post) :
    After h u (p >>= k) post :=
  bind (mid := fun _ v => u ≤ v) (Nat.le_add_right _ _) step

theorem done {a : α} {post : α → ℕ → Prop} (ha : post a u) : After h u (pure a) post := by
  rwa [After,evalWithAnswerFn_pure,calls_pure,Nat.add_zero]

/-- Sum of leaf costs from layer 2 down through the indicated layer. -/
def stage : ℕ → ℕ
  | 0 => 569485 + 914939 + 563866
  | 1 => 569485 + 914939
  | 2 => 569485
  | _ => 0

def Valid (c : PrefixCache) (u : ℕ) : Prop :=
  ∀ x ∈ c.wins, stage x.1.1 ≤ u

theorem Valid.mono {c : PrefixCache} (hc : Valid c u) {v : ℕ} (e : u ≤ v) : Valid c v :=
  fun x hx => (hc x hx).trans e

open S2795.Scheme (seqM)

theorem calls_leaf (h : Hash) (l tree lf : Nat) (co : List Nat) (save : Bool) :
    calls h (PairedVerify.NewRow.htLeafM l tree lf co save) = PairedVerify.NewRow.leafBlocks l := by
  rw [PairedVerify.NewRow.htLeafM, PairedVerify.NewRow.leafBlocks, calls_bind, calls_runM, calls_pure, Nat.add_zero]

theorem calls_leaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    calls h (PairedVerify.NewRow.htLeavesM seed l tree active) =
      PairedVerify.NewRow.calls l + htN l * PairedVerify.NewRow.leafBlocks l := by
  rw [PairedVerify.NewRow.htLeavesM, calls_bind, PairedVerify.NewRow.coefsM, calls_bind,
    calls_seqM_const h (fun _ => calls_hQuery _ _),
    calls_pure, Nat.add_zero, Nat.mul_one, calls_bind,
    calls_seqM_const h (fun j => calls_leaf h l tree j _ _), calls_pure, Nat.add_zero]

theorem chain_calls (pos ow x : Nat) : ∀ n st y, calls h (ftsChainM pos 14 ow 2 x st n y) = n
  | 0, _, _ => rfl
  | n+1, st, y => by
    rw [ftsChainM, calls_bind, calls_hQuery, chain_calls pos ow x n]
    omega

theorem seq_lower {f : Nat → OracleComp HashSpec α} {k : Nat}
    (hf : ∀ i, k ≤ calls h (f i)) : ∀ n j, n*k ≤ calls h (seqM f n j)
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | n+1, j => by
    rw [seqM, calls_bind, calls_bind, calls_pure, Nat.add_zero, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (hf _) (seq_lower hf n _)

theorem saved_chain (U pos ow e : Nat) (x : Nat) (nd : Node) :
    17 ≤ calls h (ftsChainSaveM U pos 14 ow 2 x e nd) := by
  rw [ftsChainSaveM, calls_bind, chain_calls, calls_bind, chain_calls, calls_pure, Nat.add_zero]
  change 17 ≤ 17 - e + e
  omega

theorem terminal_owner (U : Nat) (seeds : List Node) (pos : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (lf : Nat)
    (ds : List Nat) (ow : Nat) :
    4*17 ≤ calls h (ftsOwnerM U seeds pos 14 tops mg lf ds ow) := by
  rw [ftsOwnerM, calls_bind, ftsLeavesM, if_pos rfl]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply seq_lower
  intro i
  exact saved_chain U pos ow _ i _

/-- The last round alone processes 512 owners, four leaves apiece.
Only 5,625 of these mandatory calls are needed for the previous floor. -/
theorem terminal (seed : BitVec 128) (g : PairedVerify.Item) (sib : Node) :
    5625 ≤ calls h (PairedVerify.tryFts seed g sib) := by
  rw [PairedVerify.tryFts, calls_bind]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [show ROUNDS = 14+1 from rfl, PairedVerify.signRounds, if_pos rfl, calls_bind]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [calls_bind]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [calls_bind]
  refine le_trans (by decide : 5625 ≤ 512 * (4*17)) ?_
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply seq_lower
  intro i
  exact terminal_owner _ _ _ _ _ _ _ i

theorem leaves (seed : BitVec 128) (l tree : ℕ) (a : Option ℕ) (hl : l < 3)
    (prior : stage (l+1) ≤ u) :
    stage l ≤ u + calls h (PairedVerify.NewRow.htLeavesM seed l tree a) := by
  rw [calls_leaves]
  refine le_trans ?_ (Nat.add_le_add_right prior _)
  interval_cases l <;> decide +kernel

def Reached (start l : ℕ) (out : Option (Selected × Active × PrefixCache)) (u : ℕ) : Prop :=
  start ≤ u ∧ ∀ w a c, out = some (w,a,c) → Valid c u ∧ stage l ≤ u

theorem tree (seed : BitVec 128) (p : HTPos) (l : ℕ) (up : Node) (c : PrefixCache)
    (hl : l < 3) (hc : Valid c u) (prior : stage (l+1) ≤ u) :
    After h u (PairedVerify.NewRow.signTreeM seed p l up c) (Reached u l) := by
  unfold PairedVerify.NewRow.signTreeM
  dsimp only
  split
  next w hit =>
    obtain ⟨xs,ys,e,_⟩ := List.lookup_eq_some_iff.mp hit
    have old : stage l ≤ u := hc ((l,htTree l p.nat),w) (by rw [e]; simp)
    refine skip fun _ _ a => skip fun _ _ b => done ?_
    refine ⟨a.trans b,?_⟩
    intro w' a' c' eq; cases eq
    exact ⟨hc.mono (a.trans b),old.trans (a.trans b)⟩
  next =>
    refine bind (mid := fun _ v => u ≤ v ∧ stage l ≤ v)
      ⟨Nat.le_add_right _ _,leaves _ _ _ _ hl prior⟩ ?_
    rintro _ v ⟨a,b⟩
    refine skip fun t _ d => ?_
    cases t with
    | none => exact done ⟨a.trans d,by rintro _ _ _ ⟨⟩⟩
    | some t =>
      refine skip fun _ _ f => done ?_
      refine ⟨a.trans (d.trans f),?_⟩
      intro w' a' c' eq; cases eq
      refine ⟨?_,b.trans (d.trans f)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact b.trans (d.trans f)
      · exact (hc x hx).trans (a.trans (d.trans f))

def Result : PrefixCache ⊕ ParsedSig → ℕ → Prop
  | .inl c, v => Valid c v
  | .inr _, v => stage 0 + 5625 ≤ v

attribute [local irreducible] PairedVerify.NewRow.signTreeM PairedVerify.tryFts signTopM encodeSig

theorem attempt (seed : BitVec 128) (t : Top) (r : MRVal) (g : PairedVerify.Item)
    (c : PrefixCache) (hc : Valid c u) : After h u (PairedVerify.NewRow.signAttemptM seed t r g c) Result := by
  unfold PairedVerify.NewRow.signAttemptM
  dsimp only
  split
  · apply done; exact hc
  refine bind (tree seed g.pos 2 _ _ (by decide) hc (Nat.zero_le _)) ?_
  rintro (_|⟨w,a,c₂⟩) v hv
  · apply done; exact (hc.mono hv.1)
  obtain ⟨h₂,b₂⟩ := hv.2 w a c₂ rfl
  refine bind (tree seed g.pos 1 _ _ (by decide) h₂ b₂) ?_
  rintro (_|⟨w,a,c₁⟩) v hv
  · apply done; exact (h₂.mono hv.1)
  obtain ⟨h₁,b₁⟩ := hv.2 w a c₁ rfl
  refine bind (tree seed g.pos 0 _ _ (by decide) h₁ b₁) ?_
  rintro (_|⟨w,a,c₀⟩) v₀ hv
  · apply done; exact (h₁.mono hv.1)
  obtain ⟨h₀,b₀⟩ := hv.2 w a c₀ rfl
  refine bind (mid := fun _ v => v₀ ≤ v ∧ stage 0 + 5625 ≤ v)
    ⟨Nat.le_add_right _ _, Nat.add_le_add b₀ (terminal seed g _)⟩ ?_
  rintro f v ⟨e,paid⟩
  cases f with
  | none => apply done; exact (h₀.mono e)
  | some f => refine skip fun _ _ d => done ?_; exact paid.trans d

attribute [local irreducible] PairedVerify.NewRow.signAttemptM

theorem loop (seed : BitVec 128) (msg : Message) (t : Top) (r : SaltSeed)
    (fuel trial rej : ℕ) (c : PrefixCache) (hc : Valid c u) :
    After h u (PairedVerify.NewRow.signLoopM seed msg t r fuel trial rej c)
      (fun out v => out ≠ none → stage 0 + 5625 ≤ v) := by
  induction fuel generalizing u trial rej c with
  | zero => rw [PairedVerify.NewRow.signLoopM]; exact done (fun e => (e rfl).elim)
  | succ fuel ih =>
    rw [PairedVerify.NewRow.signLoopM]
    refine skip fun a v e => ?_
    split
    · exact ih _ _ _ (hc.mono e)
    · split
      · exact ih _ _ _ (hc.mono e)
      refine bind (attempt seed t _ _ c (hc.mono e)) ?_
      rintro (c'|sig) z hz
      · dsimp only; split
        · exact done (fun e => (e rfl).elim)
        · exact ih _ _ _ hz
      · exact done (fun _ => hz)

theorem top (seed : BitVec 128) : 380854 ≤ calls h (htTreeM seed 3 0) := by
  rw [htTreeM,calls_bind,calls_top_leaves]
  exact Nat.le_add_right _ _

theorem keygen (sk : SecretKey) : 380857 ≤ calls h (pairedProgram .keygen sk) := by
  change 380857 ≤ calls h (some <$> keygenIdeal sk)
  rw [calls_map,keygenIdeal,calls_bind]
  simp only [pkChainM,calls_bind,calls_hQuery,calls_pure]
  exact Nat.add_le_add (top _) (le_refl 3)

attribute [local irreducible] PairedVerify.NewRow.signLoopM Sparse.treeM

/-- Failed attempts may populate the cache. Only a returned signature
requires all three lower stages, so the floor is conditional on success. -/
theorem signed (sk : SecretKey) (msg : Message)
    (ok : evalWithAnswerFn h (pairedProgram .sign (sk,msg)) ≠ none) :
    2434770 ≤ calls h (pairedProgram .sign (sk,msg)) := by
  change evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg) ≠ none at ok
  change 2434770 ≤ calls h (PairedVerify.NewRow.signEncoded encodeSig sk msg)
  rw [PairedVerify.NewRow.signEncoded,evalWithAnswerFn_map] at ok
  rw [PairedVerify.NewRow.signEncoded,calls_map,PairedVerify.NewRow.signIdeal]
  have present : evalWithAnswerFn h (PairedVerify.NewRow.signWithFuel M_FTS sk msg) ≠ none := by
    intro e
    unfold PairedVerify.NewRow.signIdeal at ok
    rw [e] at ok
    exact ok rfl
  clear ok
  have ok := present
  rw [PairedVerify.NewRow.signWithFuel,evalWithAnswerFn_bind] at ok
  rw [PairedVerify.NewRow.signWithFuel,calls_bind]
  have e := congrArg (calls h) (Sparse.erase_tree (skSeedOf sk))
  rw [calls_map] at e
  dsimp only at ok ⊢
  change 380854 + 2053916 ≤ _
  refine Nat.add_le_add ((top _).trans e.ge) ?_
  split at ok
  · exact (ok rfl).elim
  next p _ =>
    rw [evalWithAnswerFn_bind] at ok
    rw [calls_bind,calls_hQuery]
    have b := loop (h := h) (u := 0) (skSeedOf sk) msg ⟨p,_⟩ _ M_FTS 0 0 {}
      (by intro x hx; cases hx) ok
    rw [Nat.zero_add] at b
    exact Nat.add_le_add_left b 1

end Paid

end ShrincsGolfCandidate.J6
