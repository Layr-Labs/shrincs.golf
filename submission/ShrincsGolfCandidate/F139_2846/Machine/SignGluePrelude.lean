import ShrincsGolfCandidate.F139_2846.Machine.SignGlueEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open BgsCode DigitsCarry Requests Spec Base Images
open SignStart (stack)
open SignTopHeap
open SignTopTreeBase (cycles steps)
open SignTopChildren (ChildArgs)

set_option maxRecDepth 4000
set_option maxHeartbeats 350000

attribute [local irreducible] SignTreeCache.build WotsSignIdeal.search

private abbrev treeRanges : List (Nat × Nat) :=
  [(0x1000, 0x1320), (0x4000, 0x6000), (stack.toNat - (64 * 8 + 1024), stack.toNat)]

private theorem tree_frame {s t : MachineState}
    (h : SignTopTreeBase.Frame stack.toNat 8 1 s t) :
    MemEqOutside treeRanges s t := by
  intro addr ha
  refine h addr (ha (0x1000, 0x1320) (by simp))
    (ha (stack.toNat - (64 * 8 + 1024), stack.toNat) (by simp)) ?_
  rintro ⟨d, hd, hc⟩
  have ⟨hl, hh⟩ := row_in_cache hc (bound_row hd (by decide : (1 + 1) * 2 ^ 8 ≤ 512))
  exact (ha (0x4000, 0x6000) (by simp)).elim (Nat.not_lt_of_ge hl) (Nat.not_le_of_lt hh)

private theorem search_cache {s t : MachineState} {cache : SignTreeCache.Tree}
    (h : CacheAt s 8 1 cache)
    (hm : MemEqOutside (SignTargets.writes ++ SignMessageTrial.ranges) s t) :
    CacheAt t 8 1 cache := by
  intro d hd j hj
  apply node_at_of_frame (h d hd j hj)
  intro n hn
  have hrow := cache_contains (i := 1) hj n (by omega)
  have hb := bound_row (show 8 - d ≤ 8 by omega) (by decide : (1 + 1) * 2 ^ 8 ≤ 512)
  have hi : 1 * 2 ^ (8 - d) + j < 512 := by
    rw [Nat.add_mul, Nat.one_mul] at hb
    omega
  have ⟨hl, hh⟩ := row_in_cache hrow hb
  apply hm
  rw [cacheAddress_toNat hi n (by omega)]
  intro r hr
  simp only [SignTargets.writes, SignMessageTrial.ranges, SignMessageTrial.saltRange,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> omega

private abbrev searchSteps : Nat := 85 + (61 * SignMessageLoop.limit + 16)

def cachedSearch (salt : Salt) (msg : Message) (cache : SignTreeCache.Tree) :
    OracleComp HashSpec (Option Accepted) := do
  let r ← WotsSignIdeal.search salt msg (topTarget (cache.node 7 1))
    (topTarget (cache.node 7 0)) SignMessageLoop.limit 0
  return r.map fun (i, a) => ⟨foldSalt salt i, a, cache⟩

def afterSalt (sk : SecretKey) (msg : Message) (salt : Salt) :=
  SignTreeCache.build (skSeedOf sk) 3 0#64 8 0 >>= cachedSearch salt msg

def preludeWithCache (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Accepted) :=
  qQuery (reqPrfMsg (skPrfOf sk) msg) >>= fun a => afterSalt sk msg (saltOf a)

private theorem run_search (sk : SecretKey) (msg : Message) (salt : Salt)
    (s t : MachineState) (c cost : ExecCost) (cache : SignTreeCache.Tree)
    (hs : SignStart.AtTopTree s sk msg salt c)
    (ht : SignTopTreeBase.Post s stack.toNat 8 1 t cache cost) :
    SimRun signImage t (cachedSearch salt msg cache) searchSteps
      (fun u r d => PreludeReturned u sk msg r (c.add (cost.add d))) := by
  have hm := tree_frame ht.mem
  have hpc : t.pc = 0x1104#64 := by rw [ht.pc, hs.returnAddr]; rfl
  have hsp := (ht.regs .x2 (by decide)).trans hs.sp
  have hi := hs.inputs.of_frame hm (by decide) (by decide) (by decide)
  have hret := (hm _ (by decide)).trans hs.savedReturn
  have hx8 := (ht.regs .x8 (by decide)).trans hs.answerPointer
  obtain ⟨u, hstep, hp, hu, hfail, hretU, hmU⟩ :=
    SignTargets.prepare t sk msg salt (cache.node 7 0) (cache.node 7 1) hpc hsp
      (ht.cache 7 (by decide) 0 (by decide)) (ht.cache 7 (by decide) 1 (by decide)) hi
      ((ht.regs .x19 (by decide)).trans hs.saltLow)
      ((ht.regs .x20 (by decide)).trans hs.saltHigh)
      ((ht.regs .x21 (by decide)).trans hs.saltBit) hx8
      ((ht.regs .x9 (by decide)).trans hs.failCode) hret
  let record (r : Option (Nat × BitVec 256)) : Option Accepted :=
    r.map fun (i, a) => ⟨foldSalt salt i, a, cache⟩
  rw [show cachedSearch salt msg cache =
      record <$> WotsSignIdeal.search salt msg (topTarget (cache.node 7 1))
        (topTarget (cache.node 7 0)) SignMessageLoop.limit 0 by rw [map_eq_bind_pure_comp]; rfl]
  refine (SimRun.steps_then hstep
    ((SignMessageLoop.search_from_zero sk msg salt _ _ u hp hu hfail hretU).map record)).conseq
    le_rfl ?_
  rintro v r total ⟨d, ⟨found, ⟨hd, _, _, hmem, hfound⟩, rfl⟩, _, rfl⟩ _
  refine ⟨?_, ?_⟩
  · have hb : 201 + cycles 8 + 133 + (193 * SignMessageLoop.limit + 16) < 8_000_000_000 := by decide
    have hc := ht.time
    rw [hs.cost]
    change 201 + (cost.cycles + (133 + d.cycles)) < _
    omega
  · cases found with
    | none => exact hfound
    | some hit =>
      obtain ⟨i, answer⟩ := hit
      obtain ⟨_, hvPc, hvAns, hvSalt, hvRegs⟩ := hfound
      have hFrame := hmU.append hmem
      refine ⟨⟨(hvRegs .x2 (by decide)).trans hu.trial.sp, (hvRegs .x8 (by decide)).trans hu.pointer,
        hi.of_frame hFrame (by decide) (by decide) (by decide),
        (hmem _ (by decide)).trans hretU⟩, hvPc, hvAns, hvSalt, ?_, ?_,
        search_cache ht.cache hFrame⟩
      · exact (hvRegs .x20 (by decide)).trans hu.trial.saltHigh
      · exact (hvRegs .x21 (by decide)).trans hu.trial.saltBit

/-- The up-front height-eight tree call, specialized to the main signing
frame. This is the tree hypothesis needed to retain the answer pointer
through the accepted-message handoff. -/
def TopTreeRun : Prop :=
  ∀ (s : MachineState) (seed : Node),
    ChildArgs s stack 8 1 0 (s.getReg .x1) →
    s.getMem 0#64 = seed.1 → s.getMem 8#64 = seed.2 →
    SimRun signImage s (SignTreeCache.build seed 3 0#64 8 0) (steps 8)
      (SignTopTreeBase.Post s stack.toNat 8 1)

private theorem run_after_salt (hTree : TopTreeRun) (sk : SecretKey) (msg : Message)
    (salt : Salt) (s : MachineState) (c : ExecCost) (hs : SignStart.AtTopTree s sk msg salt c) :
    SimRun signImage s (afterSalt sk msg salt) (steps 8 + searchSteps)
      (fun t r d => PreludeReturned t sk msg r (c.add d)) := by
  have hArg : ChildArgs s stack 8 1 0 (s.getReg .x1) :=
    ⟨hs.pc, hs.sp, hs.height, hs.index, hs.first, rfl⟩
  exact (hTree s (skSeedOf sk) hArg (hs.inputs.secret 0) (hs.inputs.secret 1)).bind_accumulate
    (m₂ := searchSteps) (fun t cache d ht _ => run_search sk msg salt s t c d cache hs ht)

/-- Prelude simulation retaining the fixed HASH answer pointer on success. -/
theorem prelude_with_pointer (hTree : TopTreeRun) (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (preludeWithCache sk msg)
      8_000_000_000 (fun t r c => PreludeReturned t sk msg r c) := by
  have h := (SignStart.start sk msg).bind_accumulate (ideal₂ := afterSalt sk msg)
    (m₂ := steps 8 + searchSteps) (P := fun t r c => PreludeReturned t sk msg r c)
    (fun s salt c hs _ => run_after_salt hTree sk msg salt s c hs)
  have hmap : (qQuery (reqPrfMsg (skPrfOf sk) msg)).map saltOf =
      (qQuery (reqPrfMsg (skPrfOf sk) msg) >>= fun a => pure (saltOf a)) := by
    change (saltOf <$> qQuery (reqPrfMsg (skPrfOf sk) msg)) = _
    rw [map_eq_bind_pure_comp]
    rfl
  rw [hmap, bind_assoc] at h
  have hr : SimRun signImage (initialState submission .sign (sk, msg)) (preludeWithCache sk msg)
      (63 + (steps 8 + searchSteps)) (fun t r c => PreludeReturned t sk msg r c) := by
    simpa only [preludeWithCache, pure_bind] using h
  exact hr.conseq (by decide) (fun _ _ _ hp _ => hp)

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
