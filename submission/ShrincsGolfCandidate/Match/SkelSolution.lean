-- Modified 2026-12-19 (Yukon, VM keygen): keygen 150 code words + 2,624 data bytes (VM-hosted keygen, S54KgTop); total 3,224 + 26,032 + 10,320 = 39,576 bytes.
-- Modified 2026-12-18 (Yukon, merge M9: RKursatV's signer from PR 1037 (92501051); kasimir47's verifier from PR 1035 (6439128f)): keygen 1,733 code words + 373 data bytes and signer (PR 1037), verifier 2,256 code words + 1,296 data bytes (PR 1035); total 7,305 + 26,032 + 10,320 = 43,657 bytes.
-- Modified 2026-12-18 (Yukon, signer S): signer image 5900 words + 2432 data bytes.
-- Modified 2026-12-18 (Yukon, signer C): signer image 5992 words + 2432 data bytes (F tables generated at start-up).
-- Modified 2026-12-18 (Yukon, signer B): signer 5,959 code words + 2,720 data bytes = 26,556 bytes.
-- Modified 2026-12-18 (Yukon, signer A): signer 6,028 code words + 2,720 data bytes = 26,832 bytes.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): keygen 1,733 code words + 373 data bytes (M7's keygen with RKursatV's five keygen cuts; his header lines of them follow), signer 6,103 code words + 2,720 data bytes (M7), verifier 2,371 code words + 960 data bytes (RKursatV's PR 1029, merge M8 line below); total 7,305 + 27,132 + 10,444 = 44,881 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): keygen 1,741 code words + 373 data bytes and signer 6,103 code words + 2,720 data bytes (M7), verifier 2,371 code words + 960 data bytes (RKursatV's PR 1029; its three header lines follow); total 7,337 + 27,132 + 10,444 = 44,913 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): verifier 2,371 words, 10,444 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify tramp): verifier 2,377 words, 10,468 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify foldhole): verifier 2,383 words, 10,492 bytes (36 fewer).
-- Modified 2026-12-18 (Yukon, merge M5: stage 4's limb zeroing moved into the dead NOP pad at 0x15dc, on iwantaname21's PR 1027 (733dc9e1), with hashsmasher420's gen-in-holes machinery from PR 1017 (dff842df)): signer image 6,103 code words + 2,720 data bytes = 27,132 bytes; total 44,977 bytes.
-- Modified 2026-12-18 (Yukon, verifier and keygen cuts on the packer-tail signer): the signer above with bruce-104's verifier from PR 1025 (17d518c3; 10,508 bytes) and YBHM056's keygen decoder from PR 1024 (4c9c375c) in the fall-through stage (7,337 bytes); total 7,337 + 27,156 + 10,508 = 45,001 bytes.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline start-up and dictionary base fold on PR 1022): keygen 7,365 + sign 27,756 + verify 10,520 = 45,641 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): signer image 6259 words + 2720 data bytes = 27756 bytes (start-up code in dead runtime words); total 45,665 bytes.
-- Modified 2026-12-18 (Yukon, R1: packer route table): signer image 6348 words + 2720 data bytes = 28112 bytes.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): signer 6,523 code words and 2,400 data bytes (28,492 bytes); total 46,401 bytes; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier 2,392 code words and 960 data bytes (10,528 bytes); total 46,513 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): verifier 2,390 code words and 1,168 data bytes (10,728 bytes); total 46,713 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier 2,368 code words and 1,440 data bytes (10,912 bytes); total 46,897 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier 2,358 code words and 1,520 data bytes (10,952 bytes); total 46,937 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier 2,342 code words and 1,648 data bytes (11,016 bytes); total 47,001 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): signer 6,760 code words and 2,400 data bytes (29,440 bytes); total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): signer 6,732 code words and 3,024 data bytes (29,952 bytes); total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): verifier 2,332 code words and 1,776 data bytes (11,104 bytes); total 49,509 bytes.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generator 1,752 words + 373 bytes (PR 998); total 50,821 bytes.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Share keygen loops and relocate the subsequent code. Based on the observation in Sikloon-btc PR 991.
-- Modified 2026-12-16. Share the keygen setup constant and reuse zero bytes in the unpacking region.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier is 122 words shorter (17,784 bytes); total 63,225 bytes.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier is 210 words shorter (18,272 bytes); total 63,713 bytes.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier is 250 words shorter (19,112 bytes); total 64,553 bytes.
-- Modified 2026-12-16 (Yukon, group loop): the verifier is 580 words shorter (20,112 bytes); total 65,553 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- The 136-word generator from @prasincs PR 978 runs in both images.
-- The signer also rebuilds 34,096 bytes of reflected DP data using 118 words.
-- Modified 2026-12-16 (Yukon, packed data): sizes for the packed key-generator and signer data segments.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
-- Modified 2026-12-19 (Yukon, VM keygen): UnsentAgain, TopP and SearchP6 are merged into this module (file cap); each part keeps its own section.
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.UnsentBud60Main
import ShrincsGolfCandidate.Match.UnsentProgCost
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolf
import ShrincsGolfCandidate.Match.Machine.SignAll

/-! ## Formerly module `ShrincsGolfCandidate.Match.UnsentAgain` -/
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
section
/-!
# Winning reads and call domination for the cached signer

The extra read is made only on fresh successes. The length proof counts
every guard visit, even visits to the same address with the same input.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)

theorem eval_again (h : Hash) (U : WordFn) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (U c A t k) := by
  unfold againU
  rw [evalWithAnswerFn_bind]
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩ <;> rfl

theorem link_again {U : WordFn} (hU : ProgU U) (h : Hash) (c : Ctx) (A : Judge)
    (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (askU fullU c A t k) :=
  (eval_again h U c A t k).trans (hU.same h c A t k ht)

theorem again_len (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    (asked h (askU fullU c A t k)).length ≤ (asked h (againU fullUP c A t k)).length :=
  (againU_refines h c A t k ht).2.1

/-- The signer budget uses the same prices and empty-cache laws as the
ideal program, with the indexed joint search substituted. -/
theorem V_sign_again
    {S : SearchFn} (hL : LinkS S) (hS : Signer.Like S) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60_closed hL hS Prog.prog_fullUP sk msg

namespace Again

def Dom (h : Hash) {α : Type} (p q : OracleComp HashSpec α) : Prop :=
  evalWithAnswerFn h p = evalWithAnswerFn h q ∧ calls h q ≤ calls h p

theorem Dom.refl {h : Hash} {α : Type} {p : OracleComp HashSpec α} : Dom h p p := ⟨rfl, le_rfl⟩

theorem Dom.bind {h : Hash} {α β : Type} {p q : OracleComp HashSpec α}
    {f g : α → OracleComp HashSpec β} (hp : Dom h p q) (hk : ∀ x, Dom h (f x) (g x)) :
    Dom h (p >>= f) (q >>= g) := by
  unfold Dom
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, calls_bind, calls_bind, hp.1]
  exact ⟨(hk _).1, Nat.add_le_add hp.2 (hk _).2⟩

variable (h : Hash)

theorem calls_length {α : Type} (p : OracleComp HashSpec α) : calls h p = (asked h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (asked h (k (h q))).length + 1
    rw [ih, Nat.add_comm]

theorem joint (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    Dom h (againU fullUP c A t k) (askU fullU c A t k) :=
  ⟨link_again Prog.prog_fullUP h c A t k ht, by
    rw [calls_length, calls_length]; exact again_len h c A t k ht⟩

theorem top (nds : List (List Node)) :
    Dom h (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3))
      (searchM (htCtx 3 0 nds) (htShape 3) (htHeight 3)) := by
  have hp : Signer.Plain (htCtx 3 0 nds) := fun _ _ _ => rfl
  have ha := Signer.ask_ht 3 0 (by decide) (by decide) nds
  refine ⟨searchP_eq h _ hp _ _, ?_⟩
  rw [calls_length, calls_length]
  exact searchP_ge h _ hp ha.1 ha.2

theorem keygen (sk : SecretKey) : Dom h (keygenIdealS searchP sk) (keygenIdeal sk) := by
  rw [← keygenIdealS_searchM]
  unfold keygenIdealS htTreeS
  refine Dom.bind ?_ fun _ => Dom.refl
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem tree (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (up : Node) (c : PrefixCache) :
    Dom h (signTreeS (againU fullUP) seed p l up c) (signTreeS (askU fullU) seed p l up c) := by
  have hp : ∀ i < 3, 0 < (htShape i).cap := by decide +kernel
  unfold signTreeS
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat) with
  | some => exact Dom.refl
  | none =>
    refine Dom.bind ?_ fun _ => Dom.refl
    unfold htTreeU
    exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp l hl)) fun _ => Dom.refl

theorem fts (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    Dom h (ftsOfferU (againU fullUP) seed gd sib) (ftsOfferU (askU fullU) seed gd sib) := by
  have hp : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel
  have hu : gd.pos.uLog < 7 ∧ 4 ≤ gd.pos.uLog := by
    unfold HTPos.uLog HTPos.sh shallow
    split_ifs <;> decide
  unfold ftsOfferU
  exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp _ hu.1 hu.2)) fun _ => Dom.refl

theorem attempt (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    Dom h (signAttemptS searchP (againU fullUP) seed t3 r gd c)
      (signAttemptS searchM (askU fullU) seed t3 r gd c) := by
  unfold signAttemptS
  dsimp only
  split
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w2, a2, c2⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w1, a1, c1⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w0, a0, c0⟩)
  · exact Dom.refl
  exact Dom.bind (fts h _ _ _) fun _ => Dom.refl

theorem loop (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r : SaltSeed) : ∀ fuel trial rej c,
    Dom h (signLoopS searchP (againU fullUP) seed msg t3 r fuel trial rej c)
      (signLoopS searchM (askU fullU) seed msg t3 r fuel trial rej c)
  | 0, _, _, _ => Dom.refl
  | fuel + 1, trial, rej, c => by
    rw [signLoopS, signLoopS]
    refine Dom.bind Dom.refl fun a => ?_
    have ih := loop seed msg t3 r fuel
    split
    · exact ih _ _ _
    split
    · exact ih _ _ _
    refine Dom.bind (attempt h _ _ _ _ _) ?_
    rintro (c' | sig)
    · dsimp only
      split
      · exact Dom.refl
      exact ih _ _ _
    exact Dom.refl

theorem sparse (seed : BitVec 128) :
    Dom h (Sparse.treeM searchP seed) (Sparse.treeM searchM seed) := by
  unfold Sparse.treeM
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem sign (sk : SecretKey) (msg : Message) :
    Dom h (signIdealS searchP (againU fullUP) sk msg) (signIdeal sk msg) := by
  rw [← signIdealS_self]
  unfold signIdealS signWithFuelS
  refine Dom.bind (sparse h _) fun tc => ?_
  dsimp only
  split
  · exact Dom.refl
  exact Dom.bind Dom.refl fun _ => loop h _ _ _ _ _ _ _ _

end Again
end ShrincsGolfCandidate.S2769.BudU

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme Bud ShrincsGolfCandidate.S2769.Top
open Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2795.Transfer (calls_map)

namespace BudU.Again

/-- All three programs return the ideal answer and cover its query count. -/
theorem program (h : Hash) (p : Program) (i : Input Sizes69 p) :
    Dom h (idealProgramS searchP (againU fullUP) p i) (idealProgram p i) := by
  cases p with
  | keygen =>
    have d := keygen h i
    change Dom h (some <$> keygenIdealS searchP i) (some <$> keygenIdeal i)
    exact ⟨by rw [evalWithAnswerFn_map, evalWithAnswerFn_map, d.1],
      by rw [calls_map, calls_map]; exact d.2⟩
  | sign => exact sign h i.1 i.2
  | verify => exact Dom.refl

end BudU.Again

namespace Top

variable {layout : Layout} {image : Program → Riscv.Image}

/-- Refinement of the indexed searches suffices for the completeness theorem. -/
theorem outputRefinesP (ok : ∀ p, ProgOkP layout image p) : OutputRefines layout image :=
  fun h p i => (ok p h i).1.trans (BudU.Again.program h p i).1

theorem callsDomP (ok : ∀ p, ProgOkP layout image p) : CallsDom layout image := by
  intro h p i
  rw [(ok p h i).2.2.1]
  exact (BudU.Again.program h p i).2

end Top
end ShrincsGolfCandidate.S2769
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.TopP` -/
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
section
/-! Transfer the indexed programs' compression moments to the honest experiment.
Output refinement and call domination count repeated guard visits in the signer. -/
namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2769.Bud (SearchFn WordFn againU keygenIdealS signIdealS compBlocks_verifyIdeal_le)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map
  evalWithAnswerFn_countBlocks expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (IdealSecure security_of_ideal)
open scoped ENNReal

variable {S : SearchFn} {U : WordFn}

def CompRefinesS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (idealProgramS S U p input)

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal signIdealS keygenIdealS

/-! ### Compression budgets -/

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (idealProgramS S U .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .keygen = compBlocks h (keygenIdealS S sk) := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (sub69 layout image) h sk msg
  rw [hcomp h .keygen sk]
  exact compBlocks_map h some (keygenIdealS S sk)

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .sign =
      compBlocks h (signIdealS S U sk msg) := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (sub69 layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **Compression budgets**: both are moments now. -/
theorem budgetsS {layout : Layout} {image : Program → Riscv.Image} (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image) : (sub69 layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_KEYGEN) = Match2769.zKey ^ n := by
      intro n; unfold Match2769.zKey
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => Match2769.zKey ^ (r.compressions .keygen)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg)) (fun n => Match2769.zKey ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (keygenIdealS S sk)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_keygen_comp hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V Match2769.zKey (keygenIdealS S sk)]
    exact K sk
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg)) (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (signIdealS S U sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V zSign (signIdealS S U sk msg)]
    exact H sk msg

theorem verifyLimitS {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) : (sub69 layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  refine le_trans (Nat.mul_le_mul_left _ (compBlocks_idealProgram_verify_le h msg pk sig)) ?_
  exact Bud.verify_compression_allowance

/-- Transfer the ideal security guarantee and the indexed search budgets. -/
theorem certificate_of_programs (hsec : IdealSecure (sizes := Sizes69) idealProgram)
    {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (H : ∀ sk msg, V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16)
    (K : ∀ sk, V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, ProgOkP layout image p)
    (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) :
    ShrincsGolf.Certificate (sub69 layout image) C :=
  have href := outputRefinesP hok
  have hcomp : CompRefinesS searchP (againU fullUP) layout image := fun h p i => (hok p h i).2.1
  { admission := hadm
    completeness := submission_completeness href
    compressionBudgets := budgetsS H K href hcomp
    verificationCycles := hcyc
    verificationCycleLimit := hclim
    verificationCompressionLimit := verifyLimitS hcomp
    security := security_of_ideal (sub := sub69 layout image) hsec href (callsDomP hok)
    termination := fun h p i => (hok p h i).2.2.2 }

end ShrincsGolfCandidate.S2769.Top
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.SearchP6` -/
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
section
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
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.SkelSolution` -/
section
namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- The packer (Yukon, signer A: 75 words at 0x4274, after the signer's schedule) no longer ends the signer image; its 65 helper words (with 16 packer words after them), 16 more packer words and its 56-word tail sit in dead runtime words at 0x1afc, 0x20b0 and 0x252c. -/
-- Merge M5: the packer is 75 words; stage 4's limb zeroing also sits in dead runtime words (0x15dc).
-- Merge M8: the verifier is RKursatV's (PR 1029, b9562a43): 2,371 code words + 960 data bytes.
-- Merge M8: with RKursatV's keygen fs, u18, sch, ord and dfr cuts (PR 1029) the keygen is 1,733 code words.
-- Merge M9: the verifier is kasimir47's (PR 1035, 6439128f): 2,256 code words + 1,296 data bytes.
-- VM keygen: the keygen is the VM-hosted image `S54Kg.emuKeygenImage` (150 code words + 2,624 data bytes).
def SignerCode.bytes : Nat := 3224 + 26032 + 10320

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (S54Kg.emuKeygenImage.code.length = 150 ∧
      S54Kg.emuKeygenImage.data.length = 2624) ∧
    (src.parts.image.code.length = 5900 ∧ src.parts.image.data.length = 2432) ∧
    (Survive.verifyImage.code.length = 2256 ∧ Survive.verifyImage.data.length = 1296) := by
  have data : src.parts.image.data.length = 2432 :=
    (src.parts.base_addrs (Signer.parts_fit src.length src.limit)).2.2
  have size : src.parts.image.byteSize = 26032 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 5900 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 2432 =
        4 * 5900 + 2432 from size))
  exact ⟨⟨S54Kg.keygen_extent'.1, S54Kg.keygen_extent'.2.1⟩,
    ⟨code, data⟩,
    verifyCode_length, verifyDisk_length⟩

theorem scheduled_bytes (sub : Submission) (h : sub.image = Survive.images69) :
    (sub.image .keygen).byteSize + (sub.image .sign).byteSize +
      (sub.image .verify).byteSize = SignerCode.bytes := by
  rw [h]
  exact Survive.algorithm_bytes

set_option maxRecDepth 8000 in
theorem certificate_of_open
    (ideal_secure_j9 : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
      (sizes := Red.Sizes69) Red.idealProgram) :
    ShrincsGolf.Certificate Survive.submission69 550800 :=
  SearchP.certificateP ideal_secure_j9 Survive.admission69 Survive.programs_ok
    (verify_cycles_shared rfl) (by decide)

end ShrincsGolfCandidate.S2769.Draft
end
