import ShrincsGolfCandidate.V3.CompactKeygenCarry

namespace ShrincsGolfCandidate.V3.CompactKeygenRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private def activeCount (remaining : Nat) : Nat := xmssLevelCount 384 (9 - remaining)

private theorem activeCount_step (n : Nat) (hn : n < 9) :
    activeCount n = (activeCount (n + 1) + 1) / 2 := by
  unfold activeCount
  rw [show 9 - n = (9 - (n + 1)) + 1 by omega, xmssLevelCount_succ_right]

private theorem activeCount_shape (n : Nat) (hn : n < 9) :
    let c := activeCount (n + 1)
    1 < c ∧ c ≤ 384 ∧ (c % 2 = 0 ∨ c = 3) := by
  interval_cases n <;> decide

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => per * (activeCount (n + 1) / 2) + 11 + treeCost per n

private def refTree (h : Hash) (seed : Node) : Nat → Nat → Node :=
  xmssNodeF h seed layer 0

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 9) (s : MachineState)
    (seed : Node) (cursor : LevelHead s (10 - n) (activeCount n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < activeCount n, arrayNode s 0x5000 j = refTree h seed (9 - n) j) :
    ∃ t, Trace image answer i s (treeCost 27 n) (treeCost 156 n)
      (activeCount n - 1) (activeCount n - 1) t ∧ LevelHead t 10 1 ∧
      (∀ h : Hash, answer = (fun _ => h) → arrayNode t 0x5000 0 = refTree h seed 9 0) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, fun h ha => table h ha 0 (by decide)⟩
  | succ n ih =>
    let cnt := activeCount (n + 1)
    let pairs := cnt / 2
    obtain ⟨hc, hb, shape⟩ := activeCount_shape n (by omega)
    have count_next : activeCount n = (cnt + 1) / 2 := activeCount_step n (by omega)
    let height := 10 - (n + 1)
    obtain ⟨first, prep, begin, mem⟩ := begin_level s height cnt hc hb cursor
    obtain ⟨mid, nodes, used, folded⟩ := tree_node_loop answer i height cnt pairs first begin
      (by dsimp [height]; omega) hb (Nat.le_refl _)
    obtain ⟨last, advance, next, updated⟩ := advance_level mid height cnt hc hb shape used
    have ht : 9 - n = (9 - (n + 1)) + 1 := by omega
    have he : height = (9 - (n + 1)) + 1 := by dsimp [height]; omega
    have nextHead : LevelHead last (10 - n) (activeCount n) := by
      rw [show 10 - n = height + 1 by dsimp [height]; omega, count_next]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount n) :
        arrayNode last 0x5000 j = refTree h seed (9 - n) j := by
      have hj' : j < (cnt + 1) / 2 := count_next ▸ hj
      have lj : 2 * j < cnt := by omega
      have hbranch : j < pairs ↔ 2 * j + 1 < cnt := by dsimp [pairs]; omega
      rw [updated j hj', ht]
      change _ = if 2 * j + 1 < cnt then
        loNode (h (reqXmssNode 3 ((9 - (n + 1)) + 1) j 0
          (refTree h seed (9 - (n + 1)) (2 * j)) (refTree h seed (9 - (n + 1)) (2 * j + 1))))
        else refTree h seed (9 - (n + 1)) (2 * j)
      have jc : j < 384 := by omega
      by_cases paired : j < pairs
      · rw [if_pos paired, if_pos (hbranch.mp paired), folded j jc, if_pos paired]
        unfold foldValue
        rw [ha, mem, mem, table h ha (2 * j) lj, table h ha (2 * j + 1) (hbranch.mp paired), he]
      · rw [if_neg paired, if_neg (mt hbranch.mpr paired), folded _ (by omega),
          if_neg (by omega : ¬ 2 * j < pairs), mem]
        exact table h ha (2 * j) lj
    obtain ⟨t, rest, done, root⟩ := ih (i + pairs) (by omega) last nextHead nextTable
    have path := Trace.ordinary prep (nodes.trans (Trace.ordinary advance rest))
    have counts : pairs + (activeCount n - 1) = cnt - 1 := by dsimp [pairs]; omega
    refine ⟨t, path.costs ?_ ?_ counts counts, done, root⟩
    · change treeCost 27 n + 8 + 27 * pairs + 3 =
        27 * pairs + 11 + treeCost 27 n
      omega
    · change 3 + (156 * pairs + (8 + treeCost 156 n)) =
        156 * pairs + 11 + treeCost 156 n
      omega
private theorem unpackNode_inj : Function.Injective unpackNode16 := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have e := congrArg (fun n : Node => n.1.getLsbD i) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
      Nat.zero_add] using e
  · have hn : i - 64 < 64 := by omega
    have sum : 64 + (i - 64) = i := by omega
    have e := congrArg (fun n : Node => n.2.getLsbD (i - 64)) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, sum] using e

private theorem returnRoot_output (s : MachineState) :
    readOutput CompactImages.submission.sizes CompactImages.submission.layout .keygen (returnRoot.res.toState s) =
      packNode16 (arrayNode s 0x5000 0) := by
  let t := returnRoot.res.toState s
  change readBuffer t 32 16 = _
  apply unpackNode_inj
  rw [unpackNode16_packNode16, readBuffer_packWords t 32 2 (by decide) (by decide)]
  let words : Fin 2 → Word := fun j => t.getMem (BitVec.ofNat 64 (32 + 8 * j.val))
  change (unpackWord (packWords 2 words) 0, unpackWord (packWords 2 words) 1) = _
  rw [unpackWord_packWords, unpackWord_packWords]
  rfl

private theorem keygen_trace (answer : Tape) (sk : SecretKey) :
    ∃ k c t, k < 11000000 ∧ c < 63000000 ∧
      Trace image answer 0 (loaded sk) k c 391295 389375 t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        readOutput CompactImages.submission.sizes CompactImages.submission.layout .keygen t = v3KeygenF h sk) := by
  let seed := skSeedOf sk
  let s := setup.res.toState (loaded sk)
  have initialLeaf : s.getReg .x9 = 0 := by
    change (loaded sk).getReg .x9 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x9), MachineState.getReg_writeBytesAsWords]
    rfl
  have initialZero : s.getReg .x5 = 0 := by
    change (loaded sk).getReg .x5 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x5), MachineState.getReg_writeBytesAsWords]
    rfl
  have head : LeafHead s 0 seed := ⟨rfl, ⟨⟨rfl, rfl, initialZero⟩, initialLeaf, rfl, rfl, setup_seed sk⟩,
    ⟨init_mem sk 0x2008 (by decide) (by decide), init_mem sk 0x2020 (by decide) (by decide),
     init_mem sk 0x2028 (by decide) (by decide), init_mem sk 0x2038 (by decide) (by decide),
     init_mem sk 0x4008 (by decide) (by decide), init_mem sk 0x4178 (by decide) (by decide)⟩⟩
  obtain ⟨leaves, trace, done, table⟩ := leaf_loop answer seed 384 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount 9) :
      arrayNode first 0x5000 j = refTree h seed (9 - 9) j := by
    change j < 384 at hj
    rw [keep, table j hj, if_pos ⟨by omega, hj⟩, ha]
    exact leafOn_const h _ _ seed
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 388992 9 (by decide) first seed cursor initTable
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x1104 65 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x1194 := by
    change (if (rootState.getReg .x18 >>> (1 : Nat)) == 0 then (0x1194 : Word) else 0x1108) = _
    rw [finished.countReg]
    rfl
  let t := returnRoot.res.toState b
  have finish : Steps image b 6 6 t :=
    path_steps returnRoot trivial (pin_entry (entry _ go) finished.base)
  have path := Trace.ordinary (setup_path sk)
    ((trace.trans (Trace.ordinary prep merkle)).trans
      (Trace.ofSteps (i := 389375) (answer := answer) (pre.trans (branch.trans finish))))
  refine ⟨_, _, t, by decide, by decide, path, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  intro h ha
  have hv : arrayNode b 0x5000 0 = refTree h seed 9 0 := rootValue h ha
  rw [returnRoot_output, hv]
  rfl

theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := CompactImages.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (v3KeygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 391295 ∧
    hashCalls h p = 389375 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
  obtain ⟨k, c, t, hk, hc, path, ecall, service, exitCode, result⟩ := keygen_trace (fun _ => h) sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have leftover := execute_halt fuel ecall service
  rw [if_pos exitCode] at leftover
  have ev := path.evaluate (fuel + 1)
  rw [steps, leftover] at ev
  have run := result h rfl
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (CompactImages.submission.image .keygen) CYCLE_LIMIT
    (initialState CompactImages.submission .keygen sk)) = _ ∧
    Spec.hashCalls h (execute (CompactImages.submission.image .keygen) CYCLE_LIMIT
      (initialState CompactImages.submission .keygen sk)) = _ at ev
  rw [ev.1, ev.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change some (readOutput CompactImages.submission.sizes CompactImages.submission.layout .keygen t) = _
    rw [run]
  · rfl
  · simp [Spec.hashCalls_pure]
  · change c + 1 < CYCLE_LIMIT
    unfold CYCLE_LIMIT
    omega

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (CompactImages.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk) :=
  (keygen_summary h sk).1

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (CompactImages.submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS :=
  (keygen_summary h sk).2.1.le

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    Spec.KEYGEN_CALLS ≤ Spec.hashCalls h (CompactImages.submission.run .keygen sk) :=
  (keygen_summary h sk).2.2.1.ge

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (CompactImages.submission.run .keygen sk)).cycles < CYCLE_LIMIT :=
  (keygen_summary h sk).2.2.2

theorem keygen_queries_bounded (sk : SecretKey) :
    Spec.AllQueriesBounded (CompactImages.submission.run .keygen sk) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k, _, _, hk, _, path, ecall, service, _, _⟩ := keygen_trace answer sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  rw [← steps]
  apply path.boundedOn
  rw [execute_halt fuel ecall service]
  rfl

end ShrincsGolfCandidate.V3.CompactKeygenRefinement
