-- Modified 2026-12-18 by Kasimir for paired rank labels and clipped word accounting.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Bridge
import ShrincsGolfCandidate.Match.RedPkB4
set_option debug.skipKernelTC true

/-! A successful planted signature is exactly the detached signature
at the first live digest. Failed prefix hits and the retry cap can stop
a run early, but cannot skip a live digest in a successful run. -/
namespace ShrincsGolfCandidate.S2769.Red
namespace SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
  (pm : MsgTab) (raw : CtrTab) (base : Hash)
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base
local notation "seed" => skSeedOf w.key
local notation "P" => selected w.vals w.sr
local notation "W" => wordsOf w.vals w.sr raw

def FResult (w : Plant) (raw : CtrTab) (g : PairedVerify.Item) : Option (FtsOut × List Nat) → Prop
  | none => selected w.vals w.sr (wotsLeafAt 0 g.pos).sub = none
  | some (f,ds) => f = ftsOut w g ∧ wordsOf w.vals w.sr raw (wotsLeafAt 0 g.pos) = some (0,ds)

theorem onPair_nodes (g : PairedVerify.Item) (p : VT × VT) : nodesOf (onPair w g p) = nodesOf p := by
  cases p
  simp only [nodesOf,onPair,Save.pair,Prod.map_apply,Save.val]

include hpa in
theorem fts_step (g : PairedVerify.Item) {up : VT × VT} (hu : P (here g.pos 0) = some up) :
    FResult w raw g (evalWithAnswerFn oracle (PairedVerify.tryFts seed g (sibling g.pos 0 up))) := by
  have key := offered_memo hpa pm raw base g hu
  unfold offered at key
  dsimp only at key
  rw [PairedVerify.tryFts,evalWithAnswerFn_bind]
  dsimp only
  rw [evalWithAnswerFn_bind,key]
  cases he : P (.fts (posFin g.pos)) with
  | none => rw [Option.map_none, evalWithAnswerFn_pure,FResult,sub_zero]; exact he
  | some p =>
    have hw := word_eq hpa pm raw base hu (q := p) (by rw [sub_zero]; exact he)
    have eg := final_guard w.key tab base g
    have ee := all_edges w.key tab base g 15 le_rfl [] (by omega)
    rw [Plant.tab_vals hpa] at eg ee
    dsimp only [Option.map_some]
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,FResult]
    constructor
    · rw [eg,show ROUNDS = 15 from rfl,ee,fts_open g he]
    · have h1 : (onPair w g p).1.val = p.1.val := congrArg Prod.fst (onPair_nodes g p)
      have h2 : (onPair w g p).2.val = p.2.val := congrArg Prod.snd (onPair_nodes g p)
      rw [h1,h2]
      exact hw

theorem mkSig_congr (r : MRVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
  have hs : sentNodes f o = sentNodes f o' := by
    unfold sentNodes; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold mkSig
  rw [hs, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  congr 1
  · exact funext fun l => by rw [h l.val l.isLt]
  · exact funext fun t => by
      split_ifs with ht
      · rw [h t.val ht]
      · rfl
  · exact funext fun l => by rw [h l.val l.isLt]

include hpa in
theorem assemble (r : MRVal) (g : PairedVerify.Item) {q3 : VT × VT} (ht : P topTree = some q3)
    (w0 w1 w2 : Selected) (ds : List Nat)
    (hp0 : P (here g.pos 0) = some w0.pair)
    (hp1 : P (here g.pos 1) = some w1.pair)
    (hp2 : P (here g.pos 2) = some w2.pair)
    (hw0 : W (wotsLeafAt 0 g.pos) = some (0,ds))
    (hw1 : W (wotsLeafAt 1 g.pos) = some (0,w0.word))
    (hw2 : W (wotsLeafAt 2 g.pos) = some (0,w1.word))
    (hw3 : W (wotsLeafAt 3 g.pos) = some (0,w2.word)) :
    let o3 := evalWithAnswerFn oracle (signTopM seed ⟨q3, Corr.cache3 oracle seed⟩ g.pos w2.word)
    let os := [PairedVerify.NewRow.openLayer g.pos 0 w0 (PairedVerify.NewRow.activeAt oracle seed 0 (htTree 0 g.pos.nat) (g.pos.leafAt 0)) ds,
      PairedVerify.NewRow.openLayer g.pos 1 w1 (PairedVerify.NewRow.activeAt oracle seed 1 (htTree 1 g.pos.nat) (g.pos.leafAt 1)) w0.word,
      PairedVerify.NewRow.openLayer g.pos 2 w2 (PairedVerify.NewRow.activeAt oracle seed 2 (htTree 2 g.pos.nat) (g.pos.leafAt 2)) w1.word,o3]
    encodeSig (mkSig r g.pos (ftsOut w g) (fun l => os.getD l o3)) = sigOf w W r g := by
  intro o3 os
  unfold sigOf
  apply congrArg encodeSig
  apply mkSig_congr
  intro l hl
  rw [dif_pos hl]
  interval_cases l
  · erw [hw0,Option.getD_some]; exact layer_open hpa pm raw base g.pos (l:=0) (by decide) w0 ds hp0
  · erw [hw1,Option.getD_some]; exact layer_open hpa pm raw base g.pos (l:=1) (by decide) w1 w0.word hp1
  · erw [hw2,Option.getD_some]; exact layer_open hpa pm raw base g.pos (l:=2) (by decide) w2 w1.word hp2
  · erw [hw3,Option.getD_some]; exact top_open hpa pm raw base g.pos w2.word ht

def Outcome (w : Plant) (raw : CtrTab) (r : MRVal) (g : PairedVerify.Item) : PrefixCache ⊕ ParsedSig → Prop
  | .inl c => Ready w raw c ∧ ¬ AliveAt (wordsOf w.vals w.sr raw) g.pos
  | .inr sig => AliveAt (wordsOf w.vals w.sr raw) g.pos ∧ encodeSig sig = sigOf w (wordsOf w.vals w.sr raw) r g

theorem live {W' : CWords} {p : HTPos} {x0 x1 x2 x3 : List Nat}
    (h0 : W' (wotsLeafAt 0 p) = some (0,x0)) (h1 : W' (wotsLeafAt 1 p) = some (0,x1))
    (h2 : W' (wotsLeafAt 2 p) = some (0,x2)) (h3 : W' (wotsLeafAt 3 p) = some (0,x3)) : AliveAt W' p := by
  intro l
  fin_cases l
  · exact Option.isSome_iff_exists.mpr ⟨_,h0⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,h1⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,h2⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,h3⟩

section
attribute [local irreducible] PairedVerify.NewRow.signTreeM PairedVerify.tryFts signTopM PairedVerify.NewRow.openLayer

include hpa in
theorem attempt (r : MRVal) (g : PairedVerify.Item) {q3 : VT × VT} (ht : P topTree = some q3)
    {c : PrefixCache} (hc : Ready w raw c) :
    Outcome w raw r g (evalWithAnswerFn oracle
      (PairedVerify.NewRow.signAttemptM seed ⟨q3,Corr.cache3 oracle seed⟩ r g c)) := by
  unfold PairedVerify.NewRow.signAttemptM
  dsimp only
  split
  · rename_i h
    rw [evalWithAnswerFn_pure]
    exact ⟨hc,hc.failed h⟩
  have hp3 : P (here g.pos 3) = some q3 := (congrArg P (top_tree g.pos)).trans ht
  have h2 := tree_step hpa pm raw base (l:=2) (by decide) (p:=g.pos) hp3 hc
  rw [evalWithAnswerFn_bind]
  rcases e2 : evalWithAnswerFn oracle (PairedVerify.NewRow.signTreeM seed g.pos 2 (sibling g.pos 3 q3) c) with
    _ | ⟨w2,a2,c2⟩ <;> rw [e2] at h2
  · rw [evalWithAnswerFn_pure]
    exact ⟨hc.mark (p:=g.pos) 3 h2,not_alive (l:=3) h2⟩
  obtain ⟨hp2,hw3,ha2,hc2⟩ := h2
  have h1 := tree_step hpa pm raw base (l:=1) (by decide) (p:=g.pos) hp2 hc2
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e1 : evalWithAnswerFn oracle (PairedVerify.NewRow.signTreeM seed g.pos 1 (sibling g.pos 2 w2.pair) c2) with
    _ | ⟨w1,a1,c1⟩ <;> rw [e1] at h1
  · rw [evalWithAnswerFn_pure]
    exact ⟨hc2.mark (p:=g.pos) 2 h1,not_alive (l:=2) h1⟩
  obtain ⟨hp1,hw2,ha1,hc1⟩ := h1
  have h0 := tree_step hpa pm raw base (l:=0) (by decide) (p:=g.pos) hp1 hc1
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e0 : evalWithAnswerFn oracle (PairedVerify.NewRow.signTreeM seed g.pos 0 (sibling g.pos 1 w1.pair) c1) with
    _ | ⟨w0,a0,c0⟩ <;> rw [e0] at h0
  · rw [evalWithAnswerFn_pure]
    exact ⟨hc1.mark (p:=g.pos) 1 h0,not_alive (l:=1) h0⟩
  obtain ⟨hp0,hw1,ha0,hc0⟩ := h0
  have hf := fts_step hpa pm raw base g hp0
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases ef : evalWithAnswerFn oracle (PairedVerify.tryFts seed g (sibling g.pos 0 w0.pair)) with
    _ | ⟨f,ds⟩ <;> rw [ef] at hf
  · rw [evalWithAnswerFn_pure]
    exact ⟨hc0.mark (p:=g.pos) 0 hf,not_alive (l:=0) hf⟩
  obtain ⟨he,hw0⟩ := hf
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Outcome,ha0,ha1,ha2,he]
  exact ⟨live hw0 hw1 hw2 hw3,
    assemble hpa pm raw base r g ht w0 w1 w2 ds hp0 hp1 hp2 hw0 hw1 hw2 hw3⟩
end

/-- The signer takes the same public field point as the detached stride game. -/
theorem saltAt_line (x : BitVec 256) (i : ℕ) :
    saltAt (saltSeed x) i =
      BitVec.ofNat SALT_BITS (S54.lineG (S54.seedOf x) i).val := by
  unfold saltAt saltSeed S54.lineG S54.seedOf
  dsimp only
  rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_mul, ZMod.val_natCast, S54.step_val,
    Nat.mod_mul_mod, Nat.add_mod_mod]
  rw [Nat.add_comm 1]
  rfl

theorem widen_saltAt (x : BitVec 256) (i : ℕ) :
    widen (saltAt (saltSeed x) i) = S54.widen (S54.lineG (S54.seedOf x) i) := by
  apply BitVec.eq_of_toNat_eq
  rw [widen_toNat, S54.widen_toNat, saltAt_line, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (S54.salt_fits _)

noncomputable def digest (w : Plant) (base : Hash) (m : Message) (r0 : SaltSeed) (i : Nat) :=
  PairedVerify.target (l3CarryOf w.vals w.sr) (base (wireHMsg (widen (saltAt r0 i)) m))

def First (w : Plant) (raw : CtrTab) (base : Hash) (m : Message) (r0 : SaltSeed)
    (sig : Sig) (trial fuel : Nat) : Prop :=
  ∃ j g, trial ≤ j ∧ j < trial + fuel ∧ digest w base m r0 j = some g ∧
    AliveAt (wordsOf w.vals w.sr raw) g.pos ∧
    sig = sigOf w (wordsOf w.vals w.sr raw) (saltAt r0 j) g ∧
    ∀ k, trial ≤ k → k < j → ∀ g', digest w base m r0 k = some g' →
      ¬ AliveAt (wordsOf w.vals w.sr raw) g'.pos

theorem First.skip {raw : CtrTab} {base : Hash} {m : Message} {r0 : SaltSeed}
    {sig : Sig} {trial fuel : Nat}
    (h : First w raw base m r0 sig (trial+1) fuel)
    (miss : ∀ g, digest w base m r0 trial = some g → ¬ AliveAt (wordsOf w.vals w.sr raw) g.pos) :
    First w raw base m r0 sig trial (fuel+1) := by
  obtain ⟨j,g,lo,hi,hd,ha,hs,bad⟩ := h
  refine ⟨j,g,by omega,by omega,hd,ha,hs,?_⟩
  intro k hk hk'
  rcases Nat.eq_or_lt_of_le hk with rfl | hl
  · exact miss
  · exact bad k hl hk'

theorem target_eq {q : VT × VT} (ht : P topTree = some q) (cache : Sparse.Cache) :
    (fun lf3 => (PairedVerify.NewRow.authTopStrip (topSib ⟨q,cache⟩ lf3)).2) = l3CarryOf w.vals w.sr := by
  unfold selected at ht
  rw [pairA_none up_top] at ht
  funext lf3
  rw [l3CarryOf,ht]; rfl

section
attribute [local irreducible] PairedVerify.NewRow.signAttemptM

include hpa in
theorem loop (m : Message) (r0 : SaltSeed) {q : VT × VT} (ht : P topTree = some q)
    {sig : ParsedSig} (fuel trial rej : Nat) (c : PrefixCache) (hc : Ready w raw c)
    (hs : evalWithAnswerFn oracle
      (PairedVerify.NewRow.signLoopM seed m ⟨q,Corr.cache3 oracle seed⟩ r0 fuel trial rej c) = some sig) :
    First w raw base m r0 (encodeSig sig) trial fuel := by
  induction fuel generalizing trial rej c with
  | zero => rw [PairedVerify.NewRow.signLoopM,evalWithAnswerFn_pure] at hs; cases hs
  | succ fuel ih =>
    rw [PairedVerify.NewRow.signLoopM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,PlantU.hMsg,target_eq ht] at hs
    have hdg : PairedVerify.target (l3CarryOf w.vals w.sr) (base (wireHMsg (widen (saltAt r0 trial)) m)) =
        digest w base m r0 trial := rfl
    rw [hdg] at hs
    cases hd : digest w base m r0 trial with
    | none =>
      rw [hd] at hs
      exact (ih (trial+1) rej c hc hs).skip (fun g hg => by rw [hd] at hg; cases hg)
    | some g =>
      rw [hd] at hs
      dsimp only at hs
      have dead (h : ¬ AliveAt W g.pos) :
          ∀ g', digest w base m r0 trial = some g' → ¬ AliveAt W g'.pos := by
        intro g' hg'
        rw [hd] at hg'
        cases hg'
        exact h
      split at hs
      · rename_i hb
        exact (ih (trial+1) rej c hc hs).skip (dead (hc.banned hb))
      rw [evalWithAnswerFn_bind] at hs
      have ha := attempt hpa pm raw base (saltAt r0 trial) g ht hc
      cases he : evalWithAnswerFn oracle
          (PairedVerify.NewRow.signAttemptM seed ⟨q,Corr.cache3 oracle seed⟩ (saltAt r0 trial) g c) with
      | inr s =>
        rw [he,evalWithAnswerFn_pure] at hs
        rw [he,Outcome] at ha
        obtain rfl := Option.some.inj hs
        exact ⟨trial,g,le_rfl,by omega,hd,ha.1,ha.2,fun k hk hk' => by omega⟩
      | inl c' =>
        rw [he,Outcome] at ha
        rw [he] at hs
        dsimp only at hs
        split at hs
        · rw [evalWithAnswerFn_pure] at hs; cases hs
        · exact (ih (trial+1) (rej+1) c' ha.1 hs).skip (dead ha.2)
end

end SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open SignU

section
attribute [local irreducible] PairedVerify.NewRow.signLoopM htTreeM

theorem SignU.sign_run (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    (q : VT × VT) (x : BitVec 256)
    (ht : (evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0)).top = some q)
    (hm : h (S2795.Wire.wirePrfMsg (skPrfOf sk) m) = x) :
    evalWithAnswerFn h (PairedVerify.NewRow.signWithFuel fuel sk m) =
      evalWithAnswerFn h (PairedVerify.NewRow.signLoopM (skSeedOf sk) m ⟨q,Corr.cache3 h (skSeedOf sk)⟩ (saltSeed x) fuel 0 0 {}) := by
  simp only [PairedVerify.NewRow.signWithFuel,evalWithAnswerFn_bind,Corr.eval_sparse_tree,ht,evalWithAnswerFn_hQuery,hm]

theorem SignU.first_sign {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
    (pm : MsgTab) (raw : CtrTab) (base : Hash) (hT : TreesOk w.vals w.sr) {m : Message} {sig : ParsedSig}
    (fuel : Nat)
    (hs : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signWithFuel fuel w.key m) = some sig) :
    First w raw base m (saltSeed (pm m)) (encodeSig sig) 0 fuel := by
  unfold TreesOk at hT
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hT
  have ht : selected w.vals w.sr topTree = some q := by rw [selected,pairA_none up_top]; exact hq
  have e := eval_htTreeM_planted w.key (w.tab pa pm raw) base
  rw [Plant.tab_vals hpa,show (w.tab pa pm raw).sr = w.sr from rfl,hq] at e
  have hm : planted w.key (w.tab pa pm raw) base (S2795.Wire.wirePrfMsg (skPrfOf w.key) m) = pm m :=
    PlantU.msg w.key (w.tab pa pm raw) base m
  rw [SignU.sign_run _ _ _ _ _ _ e hm] at hs
  exact SignU.loop hpa pm raw base m (saltSeed (pm m)) ht fuel 0 0 {} (Ready.init w raw) hs
end

attribute [local irreducible] PairedVerify.NewRow.signWithFuel PairedVerify.target encodeSig in
/- All bytes, including all three saved siblings, come from the first live
digest in the unshifted message table. This conclusion requires success,
so it also covers runs with a finite retry cap. -/
theorem eval_sign_planted {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
    (pm : MsgTab) (raw : CtrTab) (base : Hash) (hT : TreesOk w.vals w.sr) {m : Message} {sig : Sig}
    (hs : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m) = some sig) :
    ∃ j g, j < M_FTS ∧
      PairedVerify.target (l3CarryOf w.vals w.sr) (base (wireHMsg (widen (saltAt (saltSeed (pm m)) j)) m)) = some g ∧
      AliveAt (wordsOf w.vals w.sr raw) g.pos ∧
      sig = sigOf w (wordsOf w.vals w.sr raw) (saltAt (saltSeed (pm m)) j) g ∧
      ∀ k, k < j → ∀ g',
        PairedVerify.target (l3CarryOf w.vals w.sr) (base (wireHMsg (widen (saltAt (saltSeed (pm m)) k)) m)) = some g' →
        ¬ AliveAt (wordsOf w.vals w.sr raw) g'.pos := by
  rw [PairedVerify.NewRow.signEncoded, evalWithAnswerFn_map] at hs
  obtain ⟨sg,hsgn,rfl⟩ := Option.map_eq_some_iff.mp hs
  unfold PairedVerify.NewRow.signIdeal at hsgn
  obtain ⟨j,g,_,hi,hd,ha,hsg,hbad⟩ := first_sign (m := m) (sig := sg) hpa pm raw base hT M_FTS hsgn
  rw [Nat.zero_add] at hi
  exact ⟨j,g,hi,hd,ha,hsg,fun k => hbad k (Nat.zero_le k)⟩

end ShrincsGolfCandidate.S2769.Red
