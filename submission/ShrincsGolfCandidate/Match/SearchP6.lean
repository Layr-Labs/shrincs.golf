-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolfCandidate.Match.UnsentBud60Main
import ShrincsGolfCandidate.Match.TopP

/-! Indexed top-tree search, including batch recovery, and both honest budgets. -/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign OnlyQueries onlyQueries_pure onlyQueries_bind)
open ShrincsGolfCandidate.S2769.Bud (signIdealS keygenIdealS againU)
open ShrincsGolfCandidate.S2769.BudU (LinkS asked_only)
open ShrincsGolfCandidate.S2769.BudU.Prog (prog_fullUP only_fillP only_nextP only_askP only_tipP)

section
variable {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
variable (hf : ∀ k i a, OnlyQueries P (c.finish k i a))
include hc hf

private theorem only_tipsP (k i : Nat) : ∀ m es, OnlyQueries P (tipsP c k i m es)
  | 0, _ => onlyQueries_pure _ _
  | m + 1, _ => onlyQueries_bind (only_tipP hc hf _ _ _) fun _ => only_tipsP k i m _

private theorem only_moreP (b n k i : Nat) (l r : PSt) (X Y : List PEnt) :
    ∀ fuel es s q, OnlyQueries P (moreP c b n k i l r X Y fuel es s q)
  | 0, _, _, _ => onlyQueries_pure _ _
  | fuel + 1, es, s, q => by
    rw [moreP.eq_def]
    dsimp only
    split
    · exact onlyQueries_pure _ _
    cases q with
    | cons p ps =>
      exact onlyQueries_bind (only_askP hc hf _ _ _ _ _) fun _ =>
        only_moreP b n k i l r X Y fuel _ _ _
    | nil =>
      dsimp only
      split
      · exact only_moreP b n k i l r X Y fuel _ _ _
      · exact onlyQueries_pure _ _

private theorem only_useP (k i : Nat) (l r : PSt) (F : List PEnt) :
    ∀ ps es out, OnlyQueries P (useP c k i l r F ps es out)
  | [], _, _ => onlyQueries_pure _ _
  | p :: ps, es, out => by
    rw [useP]
    split
    · exact only_useP k i l r F ps _ _
    · exact onlyQueries_bind (only_askP hc hf _ _ _ _ _) fun _ => only_useP k i l r F ps _ _

private theorem only_batchP : ∀ t k i s, OnlyQueries P (batchP c t k i s)
  | .tip _, _, _, .tip _ =>
    onlyQueries_bind (only_tipsP hc hf _ _ _ _) fun _ => onlyQueries_pure _ _
  | .join _ _ tl tr, _, _, .join .. =>
    onlyQueries_bind (only_batchP tl _ _ _) fun _ =>
    onlyQueries_bind (only_batchP tr _ _ _) fun _ =>
    onlyQueries_bind (only_moreP hc hf _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (only_useP hc hf _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | .tip _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, .tip _ => onlyQueries_pure _ _

theorem only_searchP : ∀ t k, OnlyQueries P (searchP c t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b n tl tr, k => by
    refine onlyQueries_bind (only_fillP (only_nextP hc hf tl _ _) (only_nextP hc hf tr _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batchP hc hf _ _ _ _) fun _ =>
        onlyQueries_bind (only_batchP hc hf _ _ _ _) fun _ => onlyQueries_pure _ _

end

theorem searchP_ok : LinkS searchP := ⟨only_searchP⟩

theorem blocks_searchP {c : Ctx} (plain : Plain c) (h1 : One c) (h : Hash) (t : Tr) (k : Nat) :
    compBlocks h (searchP c t k) = (asked h (searchP c t k)).length := by
  have e : ∀ q ∈ asked h (searchP c t k), q.blocks = 1 :=
    asked_only h _ (only_searchP (P := fun q => q.blocks = 1) h1
      (fun i j a => by rw [plain i j a]; exact onlyQueries_pure _ _) t k)
  rw [compBlocks_asked, List.map_congr_left e]
  simp

theorem searchP_like : Like searchP where
  good h c t k plain h1 _ _ w g := by
    rw [blocks_searchP plain h1, blocks_search2 c plain h1, (searchP_good h c plain t k w g).length_eq]
  hard h c t k plain h1 _ _ _ := by
    rw [blocks_searchP plain h1]
    exact searchP_calls h c plain t k

theorem searchP_sign (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60_closed searchP_ok searchP_like prog_fullUP sk msg

theorem searchP_key (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16 :=
  BudU60.V_keygenS60 searchP_like sk

theorem certificateP (hsec : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
    (sizes := Red.Sizes69) Red.idealProgram) {layout : Layout} {image : Program → Riscv.Image}
    {C : Nat} (hadm : (Top.sub69 layout image).Admission) (hok : ∀ p, Top.ProgOkP layout image p)
    (hcyc : (Top.sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) :
    ShrincsGolf.Certificate (Top.sub69 layout image) C :=
  Top.certificate_of_programs hsec searchP_sign searchP_key hadm hok hcyc hclim

end ShrincsGolfCandidate.S2769.SearchP
