import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolfCandidate.Match.TopP

/-!
# What the certificate needs of the program's searches (`SearchP6.lean`)

`searchP_ref`, `searchP_ok`, `searchP_like`; `searchP_sign`, `searchP_key`: the two budgets of the programs (`searchP` and `againU fullUP`). `certificateP`: the certificate from the programs.
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery)
open ShrincsGolfCandidate.S2795.Budgets (V zSign RCache OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open ShrincsGolfCandidate.S2769.Top (SearchRef)
open ShrincsGolfCandidate.S2769.Bud (signIdealS keygenIdealS againU)
open ShrincsGolfCandidate.S2769.BudU (LinkS V_keygenS V_sign_again)
open ShrincsGolfCandidate.S2769.BudU.Prog (only_fillP only_nextP only_batchP)
open ShrincsGolfCandidate.Match (Mo errG)

theorem only_searchP {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) : ∀ t k, OnlyQueries P (searchP c t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b n tl tr, k => by
    refine onlyQueries_bind (only_fillP (only_nextP hc tl _ _) (only_nextP hc tr _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_pure _ _

/-! ### Blocks -/

theorem blocks_searchP {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) = (asked h (searchP c t k)).length := by
  have e : ∀ q ∈ asked h (searchP c t k), q.blocks = 1 := fun q hq => by
    have hq := (searchP_mem h c t k q).1 hq
    cases t with
    | tip r => cases hq
    | join b n tl tr =>
      obtain ⟨La, Lb, p, f1, f2, _⟩ := search2_log h c b n tl tr k
      rcases List.mem_append.1 (p.mem_iff.1 hq) with hq | hq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f1.at _ _ _ hq; exact h1 ..
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f2.at _ _ _ hq; exact h1 ..
  rw [compBlocks_asked, List.map_congr_left e]; simp

theorem blocks_searchP_le {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) ≤ t.hard := by
  rw [blocks_searchP h1]; exact searchP_calls h c t k

/-! ### The hypotheses of the certificate -/

theorem searchP_ref : SearchRef searchP := ⟨fun h c t k _ => searchP_eq h c t k, fun h c t k _ q hq => (searchP_mem h c t k q).2 hq⟩

theorem searchP_ok : LinkS searchP where
  only hc := only_searchP hc
  hard h _ _ _ _ := blocks_searchP_le (one_fts' _ _) h _ _

theorem searchP_like : Like searchP where
  good h c t k h1 _ _ w g := by rw [blocks_searchP h1, blocks_search2 c h1, (searchP_good h c t k w g).length_eq]
  hard h c t k h1 _ _ _ := blocks_searchP_le h1 h t k

/-- **Signing budget of the program.** -/
theorem searchP_sign (sk : SecretKey) (msg : Message) : V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 := V_sign_again searchP_ok searchP_like sk msg
/-- **Keygen budget of the program.** -/
theorem searchP_key (sk : SecretKey) : V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16 := V_keygenS searchP_like sk

/-- **The certificate**, from the three programs. -/
theorem certificateP (hsec : ShrincsGolfCandidate.S2795.Transfer.IdealSecure (sizes := Red.Sizes69) Red.idealProgram) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (hadm : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).Admission) (hok : ∀ p, Top.ProgOkP layout image p)
    (hcyc : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).VerificationCycles C) (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (ShrincsGolfCandidate.S2769.Top.sub69 layout image) C :=
  Top.certificate_of_programs hsec searchP_ref Top.again_ref searchP_sign searchP_key hadm hok hcyc hclim

theorem certificateP94 (hW : KeyW.Security.WinBill94) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (hadm : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).Admission) (hok : ∀ p, Top.ProgOkP layout image p)
    (hcyc : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).VerificationCycles C) (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (ShrincsGolfCandidate.S2769.Top.sub69 layout image) C :=
  Top.certificate_of_programs94 hW searchP_ref Top.again_ref searchP_sign searchP_key hadm hok hcyc hclim

/-- The bound of `V_search2_le`. -/
theorem V_searchP_le (c : Ctx) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchP c t k) c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) :=
  V_like_le c _ ht hc hf hw hb h1 (fun h => searchP_like.good h c t k h1 hc hf hw) (fun h => searchP_like.hard h c t k h1 hc hf hw) h0 z hz

end ShrincsGolfCandidate.S2769.SearchP
