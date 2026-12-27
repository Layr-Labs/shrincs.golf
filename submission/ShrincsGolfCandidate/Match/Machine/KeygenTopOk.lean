-- Modified 2026-12-17. Adapt the direct keygen startup from nakpolatpublic-creator PR 1013 (9052f3c2, submission fa431878) to the shared fold generator.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); the restored header lines are those of the replaced PR 1006 version.
-- Modified 2026-12-16 (Yukon, packed data): sizes and data base for the packed key-generator data segment; the installed book and descriptors are compared with the unpacked region by a kernel evaluation.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; adapted for direct book expansion.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.FoldRun
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
namespace KeygenTopP
theorem top_high {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩
end KeygenTopP
namespace Sr.TopE
def emptyCode : List (BitVec 32) := [0x00000c13#32,0x00000c93#32]
shrincs_block emptyBlock := symRun {} emptyCode 0x1000#64 2
proof_archive 762 "bVJNT+MwEL33V4zEJRVRlHZLF1UqEiAOe0BUtCoHtIqCM20s4tjYQ6ECpJX2wj/gyHHZ38E/6S9hnAS1fDiKZL9571kzz5SjtqgAlaFlYq9LuJMKBvBLpXN8gLuZLAo+nmmb8cnx9jgVuSxxTCnhQwt4Bblg/FBnuE/A6sCLtnd+9tu1ra+0mWWY5SIjYAhrxqCyWD3+BQphTGict3DQ5Y8Y/we0KdntNdgc6RTnEN12e1yMv6A772jlD8CwG1l0aBeYwbnXhZ72m++q71k9/gET1ibHPBLDDm59GAzZafX8koRuqU6vy8RioUXd4QHvLiG4WEKGQvpueSQOuGOyciHTIqwHdbGoVYkR8eaYdtsR2bR0EBxImqKI0ixLUufYvwqAScypTeysCP0/Xqoqg8h+6IxLfHOyLitUR1eJniWlLN6rq+f/rQxnMJLikjWBI23AmSZozoo+Bc2QZejEkNQlBNMJvD7BdNLm/GBkdTOdJqnK7XMeHq9RlZLIwcKNpLzq6B5KXSIM9zYFndgHuNXvNRSnFfpIvpI6TKqMpxN+fwTxbT/mBSbq8Bv6ttCFH603"
end Sr.TopE
namespace Sr.TopE
open Packed.Setup
proof_archive 597 "bVDLSgMxFN33K85yhpahLW2VQoUqghUrpYIuSpGYuTMTmZdJxqngQnDjn/hffok3oxVLu8klJ+eRe4zVlbSVJiyLyhI8lWGMWSZi8uFFKk1hrNCWwbtChz7PhS5K1AlpagEyJaEZPCtCmlqwuhG1h0cjH5SV9sW9MPGxykrmfX28o0YRRZ19yfHAx6peM+eTBUBIkimz3DR/VEXOyglMkfE3gwdh3LicXiHYdJ2j7zsltl5to+L8fGMpD/s99+60bpWW2d05hLe7oldB8GUuZKJyurHCui4Shi5EGi32OiglIyLgsU0ANMWG0SWPhSZD+plzVsGmP+jwMVyDM5iWUdaU8oaywxYx2TkjJRtVfxemqTxUkpxhJqxMkARPqJVNmppesVpjcvIj50C4FHboNnX8R4cO/dWU4/H9IdWpsrckgyK6FhajAbwy6LV7/kGvA9w+c1vf"
variable {im : Image} {fill start : Word} {s v u : MachineState} {tree m n : Nat}
  {ys : List (List Node)} {l r : Tr} {h : HalfP}
theorem Route.run (link : Route im fill start) (ready : Top.LazyReady fill d3 ys m n l r v u h) :
    ∃ a k, Steps im u k k a ∧ k ≤ 3 ∧ Routed start u a h := by
  obtain ⟨w,off,code,dec,target⟩ := link.jump
  have jump (t : MachineState) (pc : t.pc = fill+584) : Steps im t 1 1 (t.setPC start) := by
    have read := (CodeAt.fetch_at code 0 w rfl t (by simpa using pc)).trans dec
    have go : ordinaryStep t (.base (.JAL .x0 off)) = some (t.setPC start) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
      exact congrArg t.setPC target
    exact Steps.step read go (Steps.refl _)
  have exit := ready.exit
  cases eq : h.q with
  | nil =>
    rw [eq] at exit
    obtain ⟨t,run,pc,x,y,regs,mem⟩ := empty_run link.clear exit
    refine ⟨_,3,run.trans (jump t pc),le_rfl,⟨rfl,regs,mem,?_⟩⟩
    rw [eq]
    exact ⟨x,y⟩
  | cons p q =>
    rw [eq] at exit
    refine ⟨_,1,jump u exit.1,by decide,⟨rfl,RegsPreserved.refl _ u,fun _ => rfl,?_⟩⟩
    rw [eq]
    exact exit.2
structure Continuation (im : Image) (fill start : Word) (s : MachineState) (tree : Nat)
    (ys : List (List Node)) (m n : Nat) (l r : Tr) (done : MachineState → Option (VT × VT) → Prop) : Prop where
  accept : ∀ v u a h p q, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → h.q = p::q → (h.l.twins || h.r.twins) = false →
    ∃ t j k, Steps im a j k t ∧ 3+k+192*(tot h.l+tot h.r) ≤ topBudget ∧
      done t (some (h.l.pick p.1,h.r.pick p.2))
  batch : ∀ v u a h, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
    Amt im a (Top.fallback (htCtx 3 tree ys) m l r h) (topBudget-192*(tot h.l+tot h.r)-3)
      fun t z _ calls => done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt
theorem Continuation.handlers {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done) (link : Route im fill start)
    (shape : htShape 3 = .join m n l r) : Handlers im fill s tree ys m n l r done := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k,run,small,atStart⟩ := link.run ready
    obtain ⟨t,j,b,last,price,pick⟩ := c.accept v u a h p q entered ready atStart eq ok
    exact ⟨t,k+j,k+b,run.trans last,by omega,pick⟩
  · intro v u h entered ready why
    obtain ⟨a,k,run,small,atStart⟩ := link.run ready
    have hl := Sr.Top.tot_hard ready.evenL
    have hr := Sr.Top.tot_hard ready.evenR
    have ht : l.hardAt+r.hardAt = 111744 := by
      have := room3.1
      rw [shape] at this
      exact this
    refine (Amt.steps (k1 := 3) run small small (c.batch v u a h entered ready atStart why)).mono
      (by unfold topBudget; omega) (fun _ _ _ _ _ res => res)
end Sr.TopE
namespace Sr.TopE.Select
open Packed UO UO.Retry.Twins
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)
structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000
def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j
variable {d : WalkPlan} {s t u : MachineState} {i j : Nat}
proof_archive 5677 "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"
shrincs_block bgate := symRun ⟨true⟩ ((body.drop 0).take 1) 0x1000#64 1
shrincs_block bmode := symRun ⟨true⟩ ((body.drop 1).take 1) 0x1000#64 1
shrincs_block binit := symRun ⟨true⟩ ((body.drop 2).take 5) 0x1000#64 5
shrincs_block bvisit := symRun ⟨true⟩ ((body.drop 7).take 4) 0x1000#64 4
shrincs_block bbase := symRun ⟨true⟩ ((body.drop 11).take 2) 0x1000#64 2
shrincs_block bargs := symRun ⟨true⟩ ((body.drop 13).take 5) 0x1000#64 5
shrincs_block btest := symRun ⟨true⟩ ((body.drop 19).take 1) 0x1000#64 1
shrincs_block bindex := symRun ⟨true⟩ ((body.drop 20).take 6) 0x1000#64 6
shrincs_block bvalue := symRun ⟨true⟩ ((body.drop 26).take 6) 0x1000#64 6
shrincs_block bwrite := symRun ⟨true⟩ ((body.drop 32).take 5) 0x1000#64 5
shrincs_block bdescend := symRun ⟨true⟩ ((body.drop 37).take 3) 0x1000#64 3
shrincs_block brefs := symRun ⟨true⟩ ((body.drop 40).take 3) 0x1000#64 3
shrincs_block bdone := symRun ⟨true⟩ ((body.drop 43).take 2) 0x1000#64 2
shrincs_block bparity := symRun ⟨true⟩ ((body.drop 45).take 2) 0x1000#64 2
shrincs_block bright := symRun ⟨true⟩ ((body.drop 47).take 2) 0x1000#64 2
shrincs_block bup := symRun ⟨true⟩ ((body.drop 49).take 2) 0x1000#64 2
shrincs_block bsuccess := symRun ⟨true⟩ ((body.drop 51).take 1) 0x1000#64 1
variable {im : Image} {base : Word} {s t u : MachineState} {i j eb n : Nat}
proof_archive 6098 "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"
variable {im : Image} {s t u : MachineState} {i j eb n : Nat}
proof_archive 8511 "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"
variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}
def Marked (s : MachineState) (eb : Nat) (es : List PEnt) :=
  EntsAt s eb es ∧ ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0
theorem Marked.move (a : Marked s eb es) (m : Eqr s t eb (eb+24*es.length)) :
    Marked t eb es :=
  ⟨a.1.congr m,fun j hj h => (fld_congr m hj).trans (a.2 j hj h)⟩
structure Keep (d : WalkPlan) (active : Bool) (s t : MachineState) : Prop where
  rows : Eqr s t 0x40000 0x60000
  lists : ∀ i, 2 ≤ i → i < 2*d.width → ∀ es : List PEnt, es.length ≤ d.capacity i →
    countAt s (stateAddr i) = es.length → Marked s (d.entry i) es →
      Marked t (d.entry i) es ∧ ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j
  copy : active = false → Eqr s t 0x700000 d.limit
  stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t
theorem Keep.count (a : Keep d active s t) (ih : i < 2*d.width) :
    countAt t (stateAddr i) = countAt s (stateAddr i) := by
  have b := d.bounds
  unfold countAt
  rw [a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
theorem Keep.trans (a : Keep d active s t) (b : Keep d active t u) : Keep d active s u :=
  ⟨fun p l h => (b.rows p l h).trans (a.rows p l h),
    fun i il ih es r c m =>
      let x := a.lists i il ih es r c m
      let y := b.lists i il ih es r ((a.count ih).trans c) x.1
      ⟨y.1,fun j hj => (y.2 j hj).trans (x.2 j hj)⟩,
    fun f p l h => (b.copy f p l h).trans (a.copy f p l h),a.stable.trans b.stable⟩
theorem Keep.same (m : ∀ p, t.getMem p = s.getMem p) : Keep d active s t :=
  ⟨fun _ _ _ => m _,fun _ _ _ _ _ _ h =>
    ⟨h.move (fun _ _ _ => m _),fun _ _ => by unfold fld lw; rw [m]⟩,fun _ _ _ _ => m _,fun p _ => m p⟩
theorem Keep.heap (v : d.Valid) (m : MemEqOutside [(0x60000,0x70000)] s t) :
    Keep d active s t := by
  have b := d.bounds
  refine ⟨Eqr.of_out m (by decide) (by simp),?_,fun _ =>
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp),fun p hp => m p fun x hx => hp x (by simp at hx; simp [hx])⟩
  intro i il ih es room cnt data
  have lo := (v.1 i il ih).2.1
  have hi := WalkPlan.entry_room v il ih
  have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
  have q : Eqr s t (d.entry i) (d.entry i+24*es.length) :=
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp; omega)
  exact ⟨data.move q,fun _ hj => fld_congr q hj⟩
theorem Keep.sorted (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width) (limit : d.capacity i ≤ 10260)
    (room : es.length ≤ d.capacity i) (cnt : countAt s (stateAddr i) = es.length)
    (a : EntsAt s (d.entry i) es) (b : Marked t (d.entry i) es)
    (links : ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j)
    (mem : MemEqOutside [(0xeda000,0xeda000+8*es.length),(0xef2000,0xef2000+8*es.length),
      (d.entry i,d.entry i+24*es.length)] s t) : Keep d true s t := by
  have bounds := d.bounds
  have low := (v.1 i il ih).2.1
  have stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t := by
    have := WalkPlan.entry_room v il ih
    have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have size : es.length ≤ 10260 := room.trans limit
    intro p hp
    apply mem
    simp at hp ⊢
    omega
  refine ⟨Eqr.of_out mem (by decide) (by simp; omega),?_,by simp,stable⟩
  intro k kl kh xs size read data
  by_cases eq : i = k
  · subst k
    have len := read.symm.trans cnt
    refine ⟨?_,fun j hj => links j (by omega)⟩
    constructor
    · intro j hj
      have h := a j (by omega)
      have g := b.1 j (by omega)
      have f := data.1 j hj
      exact ⟨⟨g.1.1.trans (h.1.1.symm.trans f.1.1),
        g.1.2.1.trans (h.1.2.1.symm.trans f.1.2.1),f.1.2.2⟩,
        g.2.1.trans (h.2.1.symm.trans f.2.1),f.2.2⟩
    · intro j hj no
      have hj' : j < es.length := by omega
      apply b.2 j hj'
      rw [← Top.dup_iff a hj',← len,Top.dup_iff data.1 hj]
      exact no
  · have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have high := WalkPlan.entry_room v kl kh
    suffices q : Eqr s t (d.entry k) (d.entry k+24*xs.length) from
      ⟨data.move q,fun _ hj => fld_congr q hj⟩
    refine Eqr.of_out mem (by unfold MEMORY_BYTES; omega) ?_
    simp
    rcases lt_or_gt_of_ne eq with e|e
    · have := WalkPlan.slab_before v il e kh; omega
    · have := WalkPlan.slab_before v kl e ih; omega
structure ListAt (d : WalkPlan) (active : Bool) (s : MachineState) (i : Nat)
    (es : List PEnt) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d.entry i
  high : d.entry i+24*es.length ≤ d.limit
  data : EntsAt s (d.entry i) es
  sort : active = true → es.length ≤ d.capacity i ∧ countAt s (stateAddr i) = es.length ∧
    ∀ j < es.length, ¬ Twin es j → fld 48 s (d.entry i) j = 0
theorem ListAt.move (h : ListAt d active s i es) (v : d.Valid) (il : 2 ≤ i)
    (ih : i < 2*d.width) (f : Keep d active s t) : ListAt d active t i es := by
  have b := d.bounds
  have p := f.rows (stateAddr i+8) (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  refine ⟨by rw [W,p]; exact h.ptr,h.high,?_,?_⟩
  · cases active
    · have lo := (v.1 i il ih).2.1
      exact h.data.congr (fun _ l u => f.copy rfl _ (by omega) (lt_of_lt_of_le u h.high))
    · obtain ⟨r,c,m⟩ := h.sort rfl
      exact (f.lists i il ih es r c ⟨h.data,m⟩).1.1
  · intro eq
    obtain ⟨r,c,m⟩ := h.sort eq
    exact ⟨r,(f.count ih).trans c,(f.lists i il ih es r c ⟨h.data,m⟩).1.2⟩
def mode (active : Bool) : Word := if active then 1 else 0
def charge (active : Bool) (n : Nat) := if active then SFit.sortCost n else 0
def bad (active : Bool) (es : List PEnt) := active && !decide (es.map PEnt.v).Nodup
theorem sort (hc : Link im base) (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d true s i es)
    (pc : s.pc = base+52) (row : s.getReg .x9 = W (stateAddr i)) (eb : s.getReg .x21 = W (d.entry i)) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i) ∧ Steps im s k k t ∧
      t.pc = (if bad true es then base+212 else base+80) ∧
      RegsPreserved (.x1 :: .x25 :: leafClob) s t ∧ Keep d true s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  classical
  have bounds := d.bounds
  obtain ⟨cap,cnt,marks⟩ := a.sort rfl
  obtain ⟨w,rw',pw,gw,mw,ra,len,ta,tc,addr,flag⟩ := call hc pc row (by omega) cnt eb
  have data := a.move v il ih (Keep.same mw)
  obtain ⟨x,n,bill,rx,hit,changed,px,gx,mx⟩ := sort_spec hc.sort
    (geometry v il ih cap (by omega)) pw len ta tc addr flag
  have dup : (∃ j < es.length, Dup (keyAt w (d.entry i)) es.length j) ↔ ∃ j < es.length, Twin es j :=
    ⟨fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mp h⟩,
      fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mpr h⟩⟩
  have fields (j : Nat) (hj : j < es.length) : Top.LwM es j
      (w.getMem (W (d.entry i + 24*j + 16))) (x.getMem (W (d.entry i + 24*j + 16))) := by
    unfold Top.LwM W
    rw [(changed j hj).2.2]
    split
    · exact Or.inr ⟨rfl,(Top.dup_iff data.data hj).mp (by assumption)⟩
    · exact Or.inl BitVec.or_zero
  have marked : Marked x (d.entry i) es := by
    constructor
    · intro j hj
      obtain ⟨lo,hi,_⟩ := changed j hj
      have low : lw x (d.entry i) j % 2^32 = lw w (d.entry i) j % 2^32 := (fields j hj).f32.2
      simpa only [EntAt,Val,lo,hi,low] using data.data j hj
    · intro j hj no
      have same := (fields j hj).resolve_right (fun h => no h.2)
      unfold fld lw
      rw [show x.getMem (BitVec.ofNat 64 (d.entry i + 24*j + 16)) = _ from same]
      exact (data.sort rfl).2.2 j hj no
  obtain ⟨y,ry,py,gy,my⟩ := test hc (px.trans ra)
  have cost := sort_cost cap
  refine ⟨y,_,by omega,(rw'.trans rx).trans ry,?_,?_,?_,?_⟩
  · rw [hit] at py
    by_cases h : ∃ j < es.length, Twin es j
    · obtain ⟨j,hj,twin⟩ := h
      have nd : ¬ (es.map PEnt.v).Nodup := fun g => (Top.nodup_iff es).mp g j hj twin
      simpa [bad,nd,if_pos (dup.mpr ⟨j,hj,twin⟩)] using py
    · have nd := (Top.nodup_iff es).mpr fun j hj tw => h ⟨j,hj,tw⟩
      simpa [bad,if_neg (dup.not.mpr h),nd] using py
  · intro r hr
    have g : RegsPreserved (.x1 :: .x25 :: leafClob) s x := gw.trans gx (by decide) (by decide)
    exact (gy r).trans (g r hr)
  · have f := Keep.sorted v il ih room cap (data.sort rfl).2.1 data.data
      marked (fun j hj => (fields j hj).f32.1) mx
    exact ((Keep.same mw).trans f).trans (Keep.same my)
  · intro p out
    refine (my p).trans ((mx p ?_).trans (mw p))
    simp at out ⊢
    omega
variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}
theorem gate (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d active s i es)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) :
    ∃ t k, k ≤ charge active (d.capacity i)+6 ∧ Steps im s k k t ∧
      t.pc = (if bad active es then base+212 else base+80) ∧
      At t i ∧ t.getReg .x26 = mode active ∧ t.getReg .x20 = W (cell i) ∧ t.getReg .x21 = W (d.entry i) ∧
      t.getReg .x2 = s.getReg .x2 ∧ Keep d active s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  have b := d.bounds
  obtain ⟨v,rv,pv,gv,mv,addr,slot⟩ := visit hc pc atRow
  obtain ⟨w,rw',pw,gw,mw,ptr⟩ := load hc pv addr (by omega) (eb := d.entry i) (by rw [mv]; exact a.ptr)
  have g : RegsPreserved [.x9,.x20,.x21] s w := gv.trans gw (by decide) (by decide)
  have m (p : Word) := (mw p).trans (mv p)
  have atW : At w i := ⟨(g _ (by decide)).trans atRow.id,(g _ (by decide)).trans atRow.table,
    (g _ (by decide)).trans atRow.heap⟩
  have f := (g _ (by decide : Reg.x26 ∉ [Reg.x9,.x20,.x21])).trans flag
  have x20 := (gw _ (by decide)).trans slot
  rw [gv _ (by decide),flag] at pw
  cases active
  · exact ⟨w,6,le_rfl,rv.trans rw',by simpa [mode,bad] using pw,atW,f,x20,ptr,
      g _ (by decide),Keep.same m,fun p _ => m p⟩
  · obtain ⟨t,k,bill,run,pt,gt,keep,mem⟩ := sort hc h il ih room (a.move h il ih (Keep.same m))
      (by simpa [mode] using pw) ((gw _ (by decide)).trans addr) ptr
    exact ⟨t,_,by unfold charge; simp; omega,(rv.trans rw').trans run,pt,
      ⟨(gt _ (by decide)).trans atW.id,(gt _ (by decide)).trans atW.table,(gt _ (by decide)).trans atW.heap⟩,
      (gt _ (by decide)).trans f,(gt _ (by decide)).trans x20,(gt _ (by decide)).trans ptr,
      (gt _ (by decide)).trans (g _ (by decide)),(Keep.same m).trans keep,fun p hp => (mem p hp).trans (m p)⟩
def RowEnd (base : Word) (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then base+172 else base+148)
theorem row (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) {tip : Bool}
    (a : ListAt d active s i (es.mapIdx (record tip))) (sel : j < es.length)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) (ix : Index s i j) :
    ∃ t k, k ≤ charge active (d.capacity i)+23 ∧ Steps im s k k t ∧
      Frame d i s t ∧ Keep d active s t ∧ t.getReg .x26 = mode active ∧
      (if bad active es then t.pc = base+212 else RowEnd base t i j (record tip j (es.getD j default))) := by
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  obtain ⟨y,k,bill,run,py,ay,fy,p20,p21,sp,f,m⟩ := gate hc h il ih room a pc atRow flag
  have same : (es.mapIdx (record tip)).map PEnt.v = es.map PEnt.v := by
    apply List.ext_getElem <;> simp [record]
  rw [bad,same] at py
  change y.pc = (if bad active es then base+212 else base+80) at py
  have spend : MemEqOutside (edits d i) s y :=
    fun p hp => m p fun r hr => hp r (List.mem_cons_of_mem _ hr)
  split
  next dup =>
    exact ⟨y,_,by omega,run,Frame.of_row h il ih sp spend,f,fy,by rw [if_pos dup] at py; exact py⟩
  next uniq =>
    rw [if_neg uniq] at py
    have data := a.move h il ih f
    have ent : EntAt y (d.entry i) j (record tip j (es.getD j default)) := by
      have e := data.data j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have idx : Index y i j := by
      unfold Index
      rw [m]
      · exact ix
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    obtain ⟨z1,r1,p1,g1,m1,x6,x7⟩ := index hc py (by omega) p20 p21 idx
    have ent' := ent.congr (n := es.length) (t := z1) (fun _ _ _ => m1 _) sel
    obtain ⟨z2,r2,p2,g2,m2,l,r,li,ri⟩ := value hc p1 x7 (h.1 i il ih).1
      (by have hi := a.high; rw [List.length_mapIdx] at hi; unfold MEMORY_BYTES; omega) ent'
    obtain ⟨t,r3,p3,g3,m3,done⟩ := write hc p2 (by omega)
      ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20)) ((g2 _ (by decide)).trans x6) l r ent.1.2.2
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19 ∨ q = .x26) :
        t.getReg q = y.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl|rfl <;>
        exact (g3 _).trans ((g2 _ (by decide)).trans (g1 _ (by decide)))
    have fh : Keep d active z2 t := Keep.heap h (Top.out_sub m3 (by
      simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false,cell]; omega))
    refine ⟨t,_,by omega,((run.trans r1).trans r2).trans r3,
      Frame.of_row h il ih ((keep _ (.inl rfl)).trans sp) ?_,
      ((f.trans (Keep.same m1)).trans (Keep.same m2)).trans fh,(keep _ (by simp)).trans fy,
      done,⟨(keep _ (by simp)).trans ay.id,(keep _ (by simp)).trans ay.table,(keep _ (by simp)).trans ay.heap⟩,
      (g3 _).trans li,(g3 _).trans ri,?_⟩
    · exact fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
        ((m2 p).trans ((m1 p).trans (spend p hp)))
    · rw [ri] at p3
      have lt := ent.2.2.2
      have iff0 : W (record tip j (es.getD j default)).ri = 0 ↔
          (record tip j (es.getD j default)).ri = 0 := by
        rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
      simpa only [iff0] using p3
variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}
def budget (active : Bool) (tr : Tr) :=
  (if active then SFit.sortTree false tr else 0) + 48*nodes tr
def Walk (im : Image) (base : Word) (d : WalkPlan) (active : Bool) (orig : MachineState)
    (tr : Tr) (i : Nat) (st : PSt) (j : Nat) :=
  ∀ s, s.pc = base+28 → At s i → Index s i j → s.getReg .x26 = mode active → Keep d active orig s →
    ∃ t k, k ≤ budget active tr ∧ Steps im s k k t ∧ Frame d i s t ∧ Keep d active s t ∧
      t.getReg .x26 = mode active ∧ (if active && st.twins then t.pc = base+212 else
        t.pc = base+172 ∧ At t i ∧ Placed t (st.pick j) i)
theorem pair (hc : Link im base) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Walk im base d active orig tl (2*i) l x) (R : Walk im base d active orig tr (2*i+1) r y)
    (pc : s.pc = base+28) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (flag : s.getReg .x26 = mode active) (keep : Keep d active orig s) :
    ∃ t k, k ≤ budget active tl + budget active tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧
      Keep d active s t ∧ t.getReg .x26 = mode active ∧ Slot s t i ∧
      (if active && (l.twins || r.twins) then t.pc = base+212 else
        t.pc = base+172 ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,kn,fv,out⟩ := L s pc a ix flag keep
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  rw [Bool.and_or_distrib_left]
  cases eq : active && l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,xu,mu⟩ := back hc out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have ku := kn.trans (Keep.same mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    obtain ⟨w,m,bm,rm,fm,km,fw,res⟩ := R u pu au sy (xu.trans fv) (keep.trans ku)
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : active && r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,xt,mt⟩ := back hc res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        (ku.trans km).trans (Keep.same mt),xt.trans fw,fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,ku.trans km,fw,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simp only [Bool.true_or,if_true]
    exact ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),kn,fv,sn,out⟩
def Source (d : WalkPlan) (active : Bool) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip n, i, .tip es => i < 2*d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record true))
  | .join _ n tl tr, i, .join es l r _ _ =>
    i < d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record false)) ∧
      Source d active s tl (2*i) l ∧ Source d active s tr (2*i+1) r
  | _,_,_ => False
theorem check (hc : Link im base) (h : d.Valid) {tr : Tr} {st : PSt}
    (data : Source d active orig tr i st)
    (wf : Wf tr st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Walk im base d active orig tr i st j := by
  have b := d.bounds
  induction tr generalizing i j st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s pc atRow ix flag keep
      obtain ⟨ih,cap,src⟩ := data
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.cap)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,kt,ft,?_⟩
      · cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] at bill ⊢ <;> omega
      rw [PSt.twins]; unfold bad at res
      split at res <;> rename_i cond
      · rw [if_pos cond]; exact res
      · rw [if_neg cond,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s pc atRow ix flag keep
      obtain ⟨hi,cap,src,sl,sr⟩ := data
      have ih : i < 2*d.width := by omega
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.1)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      have cost : budget active (.join m n l r) =
          charge active n + budget active l + budget active r + 48 := by
        cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] <;> omega
      rw [cost]
      have cond : (active && (PSt.join es u v step qs).twins) =
          (bad active es || active && (u.twins || v.twins)) := by
        simp only [PSt.twins,bad,Bool.or_assoc,Bool.and_or_distrib_left]
      rw [cond]
      cases dup : bad active es
      · rw [dup,if_neg (by decide)] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := (wf.1 e (getD_mem sel)).2
        obtain ⟨w,pre,pw,aw,sp,xw,mem,xl,xr⟩ := descend hc (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        have fw := frame.addRefs (by omega) hi sp mem
        have kw : Keep d active s w := kt.trans (Keep.heap h (Top.out_sub mem (by
          simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
            implies_true,and_true,false_and,exists_false,or_false,cell]; omega)))
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl sl wf.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr sr wf.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',bound,go,f,kz,fz,slot,out⟩ := pair hc (i := i) (by omega) hi lc rc pw aw xl xr
          (xw.trans ft) (keep.trans kw)
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,kw.trans kz,fz,?_⟩
        rw [Bool.false_or]
        split at out <;> rename_i branch
        · rw [if_pos branch]; exact out
        · rw [if_neg branch,PSt.pick]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move slot⟩,out.2.2⟩
      · rw [dup,if_pos rfl] at res
        simp only [Bool.true_or,if_true]
        exact ⟨t,q,by omega,run,frame,kt,ft,res⟩
open Packed.Setup (d3)
variable {stop : Word} {m : Nat} {l r : Tr} {ys : List (List Node)}
proof_archive 2071 "lVRNb9tGEL3rVwyQC1kTxOrLsh3o4LgpkCJpg7hIDoIgUMvhB0pyid2VKTXIqZf0V+RSoO3f0i/JzFKUrFiOUcGQPLvz3ryZfbsxJqCVsr9FeQFX8Do3FrwXuX2PEoYDH66mPYCZWIv+SAhxnjwbDgKK6F8h+8N9NLyQl4dIiLjdIyyAWMtknCT3wUKMO3C83O/NezGpkSpG8DRaknNPiGdPK9xJ9JYq3sDZGXgzghLvYCQ7wXO3fvPrjy8XRmnromVkZfaGv264Hi11U/DpwzHX69kMlcbSiVoUWKU2+3/a3AQ81xPDONEPd0RTGAgBbaVu7WrqWHbhIqprrGI3l3doV7pi5QbBWFVTwQ9Kx1S+OZbjBrL9/CeoJAkgRq7+qjJWr6TNVQUNVTaqpCmHjswLf75+DeFaMIBEbz//A7xxNhAXZyZPq5drSyoGfd5nLBXvtXQrjcDUUVFgDF5ekpJXZZSif0roFbzVFKKjM9Ro9TsQxCU2GWok3QVGd0iZrL8JgE/n2nKW10nyYdbMncjdSA6FGiJwJ0sED5B9Gs3s2BiUzsd+InssRj4cm4TFReZU8mRC1J1/9p7J27nAx6Pj+QQfH3HLp9YrmTyq0J6QM1DT2sfvHPiw/c5whyPpGNw+z+xb7RdC+NAqmsJyQ3C1pLCC7Zd/a41JvmZEoNHY7Zf/OOl2pe/yOwx/UkV82Q9NXeR24QRmkuAZn1/JDJTbVgvNagkHMhAwHlD5DcgsqlKEBWz/+psvw3N2ax6jzwfTwMxkqtmNLlTJL5GF8xF4ox9I8hTEMwoSrUrQSRHssqI4XvyBWs2BklkFMeE6kpb7af94NTgtbDyCyRPKaAgBkTSPMQyg/30CGiVPsn0bHyEZPklyGtgfnMP55Anodwr3L4cwebr/nRn2Tm/vbOvc09Yjz9a8a0L6mcLhKrd+vbVYGwYYapxaN6FB+/ZmB31ozCaQAT9upCmwkU6x82YmQyem86HGKOZ1b9dvgnSZF2QNSSZs2DhUkvs1eVlHsDJ5lUItfT+0OqoMN91RpYr00zOWV5HesGBGnn5Au+f1dBvgisHsPldQYqn05lqnqxIra95HRR7z4rWUaEyAa5TuCX+hgzeRzPIKb21kkQu8wzSo5dwxt1aXqko1cUEnoJ3R/iq4cYeGe3ADota8do2sUMDC730F"
shrincs_block bbatch := symRun {} [0x24c0006f#32] 0x1000#64 1
shrincs_block bmiss := symRun {} (rootTail.take 1) 0x1000#64 1
shrincs_block bhit := symRun {} ((rootTail.drop 1).take 4) 0x1000#64 4
shrincs_block bfail := symRun {} ((rootTail.drop 5).take 2) 0x1000#64 2
proof_archive 13335 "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"
variable {v a : MachineState} {fill : Word} {h : HalfP} {sp : Word}
proof_archive 7397 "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"
variable {A B : PSt} {L R : List Nat} {start : Nat}
proof_archive 5654 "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"
shrincs_block popMarked := symRun {} popMarkedCode 0x1000#64 2
variable {pc : Word}
proof_archive 9062 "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"
end Sr.TopE.Select
namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}
def enterCode : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x00001b37#32,0x08700b93#32,
  0x0284bd83#32,0x000b3423#32,0x180d8a63#32]
def limitCode : List (BitVec 32) := [0x0184e303#32,0x0004e383#32,0x18737663#32]
def partnerCode : List (BitVec 32) :=
  [0x000a0c13#32,0x00030c93#32,0x00c0006f#32,0x00030c13#32,0x000a0c93#32]
def completeCode := enterCode ++ limitCode ++ [0x000d8393#32] ++ leafCode ++
  selectCode ++ partnerCode ++ ptrCode ++ flipCode ++ popMarkedCode ++
  packetCode ++ askCode ++ ecallCode ++ reduceCode ++ countCode ++ saveCode ++ [0xe60d9ae3#32]
theorem complete_length : completeCode.length = 108 := rfl
theorem shared (hc : CodeAt im pc completeCode) : JoinBlocks im pc :=
  ⟨CodeAt.sub hc 66 14 (by decide),CodeAt.sub hc 80 4 (by decide),
   CodeAt.sub hc 84 1 (by decide),CodeAt.sub hc 85 8 (by decide)⟩
shrincs_block enterBlock := symRun {} (enterCode.take 5) 0x1000#64 5
shrincs_block kindBlock := symRun {} (enterCode.drop 5) 0x1000#64 3
shrincs_block limitBlock := symRun {} limitCode 0x1000#64 3
shrincs_block tipPtr := symRun {} [0x000d8393#32] 0x1000#64 1
shrincs_block againBlock := symRun {} [0xe60d9ae3#32] 0x1000#64 1
proof_archive 14208 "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"
variable {tip : Bool}
proof_archive 19667 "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"
shrincs_block leftPartner := symRun {} (partnerCode.take 3) 0x1000#64 3
shrincs_block rightPartner := symRun {} (partnerCode.drop 3) 0x1000#64 2
proof_archive 15755 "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"
shrincs_block skip := symRun {} (flowCode.take 1) 0x1000#64 1
shrincs_block returnTip := symRun {} ((flowCode.drop 1).take 1) 0x1000#64 1
shrincs_block checkFull := symRun {} ((flowCode.drop 2).take 3) 0x1000#64 3
shrincs_block checkHead := symRun {} ((flowCode.drop 5).take 2) 0x1000#64 2
shrincs_block pairIndex := symRun {} (flowCode.drop 7) 0x1000#64 3
proof_archive 16003 "7Vtfb9xGkn/3p+jDPYS0GN7MSBrZSmzDyVpIcPbGkIP4AkFHcMieIUf8N2RzRtLuAgssEOzd0+JwwD4GWBxwOeDe733vm/iTXFV1N9kkZ8aSz4tggY0CaabZXV1df39VTYuI5yVP2bxOEmZFATtlX+Yhfy5YnLIiYAF8seFBAQ8qFwaewOjB0eHEfsDgPysQ17QkE/xasIrFMNmHkTeJP8OvjM9Y4Bds7icVZ7yy2SktfPf73zHhsDeCFxVuVbEj+BEw/p9MyH2seA4L3IRnCxGxz4mMiHhGDBxPGEeK+PlkYuM6osvYOV9Ur0te8XLNQ3bhXk8d9/rkEnaQ1N/9/rescGCTBRev4OQFbFW1X06fsNkNkIr8NWd5xjsCsdTZmTVP8g2Ou8K/4mxs4zo5z63qGQNBjkeP2JhZsxsW8iAGKWqiZY2Tq5v0vM68kid5wKqruGDlPKENKwbSFmW8jv0E1iRcMLkCJrlwMLcSrsjfCF/gXKsZLgKXr/0Exg40o58ejR5P/356ZDebF0CK1a0ij0Z04rVkxMvnc9Q6LGVH4xGoBJ4DX3p1MJTG0Qik0YojLPOCTWwplsNtYhmP2OE2sUQxTvbdKF5EjajyDbEL2gG1Mvf6MbD9RSy+44Gbz3/pCzY9AgmgKJ6HYYnWBzTAJl1YqYlUYGMDiQcRD67O0OhR7AFIGCRjkeYZq+K0AFUkN+zinFd1Itx8lsSLymlWocCdb3DQ9ZNEfYryJKwcZIQU4byQf4AVR9lmw6njBwGvqu/8JA6d0s8WXH589eLVN+ffe198/+2LN84XeZ64fhZ6fOWJsuaOlJj+Cn81XSUSkYNIPD8Mnc4ASeqSpuYpX/i2sqo1SsUCvy39QLzNyxC0btXaFayO2A/Y5IgMiY1s95aX+YtrwbMQ5K+Ibe5ObDsR0tU6A32vJd+g6tb9tVsyVmdzkDNb05dywy5QvmDAdEo8fM8gJkfOux/+AIYV5HUmHPr9XIkjiFD0YL89vpt44A1ZtRvuvMZYPpOC1afYoJ9smnkYuAb8bzr8Sw6TOI0/Mmfs4u1lj7sFMLcrSNbKoKyOpZsRp+4/02GnPlDxoA066I1E8M1NSqthgbkvul5NzErGRkPOMG5T9NtDoiISJZ/HED3f/fiT55S1C1LLKvJ955nnLEZqYGGGHvOzM68z5rEnT5Hkux//64FUTrOtOr9XBKggrR5IUX+3diFCgP1TbjoaTx7B2WVyghCKX2wdkA3ZKCUZkaaKINhZmhpOQCdn7374d/bn/x4kQmBcqld5Oixy1pmzCS6RvdmNF/gVrximr95SePzn/6HFvtqZO1kudEjxKFM7MRyVYg5+oCEwjirOFsNcASlCHZRhWpbpYusWRKeJZvfdQgoWsj1tIRRwWdUcpHR35HKskQvmG8AnnyNlmJfBdBj4ipdcwZigLpFmXVZ5ycJDQjOVYKvdEGYCPwMIs4K/YMYNcjmZtshlOjKRiyXaIDltnTnifvicsBWRHrpug20UHUQ4voFwfBPh+F2EsyWjH0+GGf1YZfTJ1ox+COfektF3J96v4Egq8RLauVvixVX3SbyoUvevK/s2apKf2ux7ONmZfWXihAhsZk7DaIapUz1tMlAjqD1p9HByuSXdmUFXx1oU/f5o/cGxds2ePGEjDAM62I7MYHtkBtvjST/YkqD4CuXEFBmMrspBSUzEBybjjgrjbImngkTKr0FZDCKDiyJ0x2asvTUImxHw4tbhKxcM+3ZnfDue0FkYBode/ITVqWBEoHwfBQTs01EnPFYc2Q/59T1CJEQlGSLlwlNm2OJkCpPegivBuiKv4OEIQih9rVLwSJwtYGTyz1gm7QqUh/DTCZSw7Rg4lyPtZiPazAJL/HRs/8PkYLy30JuMulXe/yMGYmDuhcCTraHveFDMdFzCjHyFH5dfk0SNyKfqPGegUJDG4cnjKRtLhcpYA951b8/S7tNR4sGY/OLp06dQo0rvQMsnhaPP+UUBQVg5AUS8fO5JV+CrBw2wdGDAraJ4Ls6hZsNnXhivvSLfIAkZIrQdirjwSuDtrlaoLBDldspe5gGcOERRu0AIUYwNge2KXcO6OOxa6COymVhneXwaHoIjF+4veBWUcSHyEoAhu6lgMQQ9tOFz/CNn0ZPhPpIah6DNXqwh9BgT5Ede2UiPg/UjiK1gF+C4odkhaKyQHvI8FdIxrJkvgug18C2+FNdw4JHks10NzHR2HE8OppOHFjz7tAF6tq1cBK1BgLl7sDZJKrAL9YDJgYMWG8oypeuSiLX6Lqn9SH9t/ZGZ85QWaPkW8QsUMj77Mk8LyIY8/BZOFMseDzBsUg0S7pdnZQ5GxCygxTNR3mBKaplXrDdLwMlfrL6pRQU+ifUKegCmwt3LbYocnbCA5ooDqBEPBW7N4xLUGwU2ei6aJtgeGBgZEZgGKl85EqaQGXiTV9SAJ7VWPf1jX7aBAnTv4lTaD0OJRAng6zgnBm5zEsmV0uGcU3AJoJYthFMVDgCXEETrhHnGnVvhpDyVnk+nSOLsaksPazrEeGN7XzPr8fZmVuJXYoDxSi7qMvtW9bSIA8EK0WtqEQBqpvbrTIHOZD7TdaZo2lvTYXtrXQQEg0wL3trfmkK6xCbXiS5YlDYsVEdFmcq6GuNaEIf1j/gBUgKdNuEeHUv+oQWk5WeebbtpnuUyVrSatGRQ1j8RhueoZbmUAeis9FOuA4aSDui5u1YGdqcdNCN9PhN+nOGiM0AcDhi3UyX+zIlip4pvoc7CXlSeOqEvfFiBG6DNwEoJa5RVgQyVWa1LNzSclqysTx1ODIew+hzZ5q4SaOLWsBp3dwtREhvU7aPjLKVcaBB/4YCjqlxgFv4H2965mbL5kM9ZWKIQLEozAhMEBgeMmqcM8hV8f8nO4fPrN0JH35cxaPX1iwwk8MO/yW8Wouj//aNcgaPfAEpPOEYr9pVfRW8KHgAlvRCV+WsIKA4CSeCJ7IFXzWhxerrCcYCwFKr+5T+M6CMrQ7lCQtkwV5EM3QRbAH9gfnX1GjADngP5L9QEediA6TPiM4tXBwcX/NJmqyb9pvD7tTcQTcr2CMf6J/Y9Jl/zkAyrAkgrPGlW8KoziVkr/d0UopY1MQIMpx2WcScLqR70ExnKBItu9kQXyWFOYjkjsWw7P6xYNZmAmTI/G4r8zJhJsr8Tg2ctf2fI3sWl3eQOCOV1IOI8A6YXPOMllJa3iNmBr00sIjKKLE50MsZ0QcdwkCEPU4GstJrCIgKBDsyGpkCVQLBt7iEWjyQgq2eIxLBKRNiWcDUOJR0NXj7QAABpkyo//+ypWXqTCJzIAbJY6V72tsogwUeXdIwgzypWwEHjaHCcDz5EIwbnZziXQ1nbr6ocgiB25LZZJeSWdthqxqE8sQ/GTAd+pzEtubEpOmI0zxYlG7dQDW/QuO5VGM0zdCa1hQfAHAp/xxzCghA8Is90cQjKaGIAhcQgyWfaKRGegalScXV6CqyF8TzmYRMp6iKk6gIxTb9HluRY712fjPA/qcmZxtnwpIu6JCF5A7hkGQEse0uqM3EX2hOoJoB0I2tgCX9uWAQyZVHOkLTZH78B3h5NjhgEmkj2OGTlEjW22LQ0dDfGSwQlZ9UMaZocqqlhX/Y7UfIgTts9IuHPc3DsxIPE4yHXchCbnDgC7u3IZieQSWJIAeqv7CRhV6m1QN1LMY57k7Cb6H7H+VmZ18bzZRQnIaBGfy54yX61lEniN+xXvkwqv3mvsXQQetYgc92QwLQzIcvDDm3PPOOl+rqEL0vcZCnNA02XG/EH9oCPfhCLm6ZQ9D/BrCj5hx2XzLeNAYED3fJgjS3Dtrj8Tn59wt4Aai3cIvEzT06BIq5BywMHao9L7UBa4Y7hGxwV1arsPJYH0TZquxPqPRHRGQd1csmJonUwOXrYOWR3ryXu9dZPrl4Dly6iOE8RkRzD3iDLZdRezS7oBs7/RN/OUruODgpn92Z5nYWVO74kP5QzWjAKpZMJOYEIfut0Sp55jqLt6NmuDI/PPIltwTmUw75tfMEyYxXYAkg3svEbQ+bZo11XPdJyJeaFbQGL7vI+3MUMtalffB1e0zH/Kv0T66kPecuj53fbXvrYcVtiIfS179ZPJDPqNBCVa3Y805o8hP1e4vzBODYIz3e2jpY5GKTEdQkru52d3Y2gfavQdcyXXTrRq/Pai+IJ98gSEuRL1wAUVklPSnpy3nmi26pq2fT4+PCYWidqNg0o+ikGxFeg6q9pd1gCkySCVooAHsTwTnDYh6J6o9eFaooPm52cqN4SH/aW1Fc27neTDmU3Kb7Ge0kYUg0gaUVCNYtaCxLqvs3o7PSP1pY6eqLUhditi3ZJS3YOYeVwsru9BLX/lqs3QlXdm7e7JLWWbBc5DhtQZnqjXgkYpxn4qf/+BLXulgD7ClmQuhgjJEz0SuzLgobaBxhOvIonc+a6NuSRcSdUr52yhjpk7SzWTrpWAZteDYOYAdEBHR9tXreLJT5PBEXEYt2hVcsLoaJ28KrEWdROWiuK8s4WSBZrPCTGE/A4vHp1rzgv2GJthmsZXNwKMWO6ttu9EU1bqkVgSxbqDgsbZ+YHV06xceLw2llsnHSjOGivRZAL+daDZS1qlJWxs3ppAJ6stz8hGrZtdnsoimkVpXiVh1EVL/hseitk52tnVrphXrtlWhvfUti/7XIN3+DQMF6/LbFY6/cd6l1ZUBObD4gpw6Y3ehaazuZ9dIKNkRM2hGfk7c+PP/X1O++8eGHNt8sWV83quSqj9s0q/TC+dqyUXosxxkXJ+XuWk+1dgRobSUsi1U2a2kYbdU4ly7bqZbOrUUeUuq06GjKoBpi9TJz8XOHkftJbsucmHEWE89y42G1NHhtrDY661ZDLADwwR11zAjMOTL805ivQZQ2ZNmWR1SnwYm32va2w6Vw843ZgQR0NyLAgp+s/KbhofdnEN/8GaWAkg7JWXh+1LfhigzgVrM6IDjy1iTtwd2z7o3Cx/yo/qVIVcYFF6pTAEX/ZMpVvay/K09sMUhpeG1EyhjSbiG4Hv9MyfqxbxtNH2GYHxo3XkbTlYWiy+81kODK1kPXAM882bwG44gt9CrMs3gDwlRMIJ1g52D9wfHGGdwALkKWQKmt7u3tXzLWji51vSD3QV0pLFi1RNlYq6LNtOs/S1p3YX2AbCOKJRU15GQGt2EjfoEkAvqVoeomUAtkrHxSWcboHgMGzLU3IIIfvEmioteA3eIlBQeesTdxE/0DOxBROCxE2nZw8lFdg020wBIi8D0ic0bo+IlHtQEXD2tl87F6yUefRHJpux0IXDWzZeSkmBdpsJmfvBi53gixdmoRUmpICbxA+pKTo1e73KClWHwi+94DjFdoehvMtPUqQ0k/qHZEhTFZte1gO9tTrEh5M9TWspT0BxNCz/3abqm0hfxAgk2+3pAWU+7uOqd9ykTG5qb4BP+JtDhThutpu2qKEGxWYhLqzeQPGUhVpWBcKa+ILLkCIhiSs3ElESUVSwnhSyLuf3Tg24XOEsXRp1nSUtxUyD/rtZBObGm8AYWDI6V4xT9Zc0m8xnCzS6xlaRi+/CoVqheM1QfZjQNoOoIbIL7kWLdeEJJcGkmxebVmaSHIpkaToY8eW0F7wKLrgUewBfXuuTKfGlWk/+93x+vRuF6hGdsNrUUnTIUhHQu+yL1O5/uvsz/i6e08e5SjIZBQdqp/zWcsB2ISJRPDG0ngNoyHfXA/cQczqZrRha9k0wwxuuia+UylHhlIQSv0F9dAcwFDFuqeLtVTFeq8m1nsUgY6yRREQK7eLG0dLyTMwUzaXM7RlVNJZAKw1TIKbXICfNK/Gv/vXHyhz2jDZ7mpmLRXTpESM9vd62+mjtNpWf+uy/exdttUQIqhL924rrX9f/ZEBxPvaRzvvqKstt9TGla52MgJ9EoHALmijaJOkpxRfb4uBN3wv476XxIRs7nZPjFPvwU9CCzqZFmMnUWlz4zZIoV4M1rd0w/e2LOqqy92xIlW7SzeU3uazGdWdZP/E1qCctIfh9pn8Zzyq+quh+jPKHvUaGIbbogYwEtRtRVc7t3XTcDNO1/nXIAfj4V2YAQ/Vmlt5r2RMaf49k7KniauvsFsR0VKATAnOA7UXNYiEBas9PTbZSdNC8NUVYlqjSBFQGVmo/ZhQurzzXE29f3FE+SfJgYJt9gT8mqE8TaXjmWSBrhuP972j/2y7dvGFFrAgWdsjGi/KOMD8SfV5nK0dfh2LXmnPPogDBAswyG4FSw2AiXdrp+zFqgRL69WUVvdmsde3HtgMomsp0W2j+B6YGpdHX9LFXfyJGpQ3aoqzu93hm/9uA0/3sHuX//Ev3BrwsOfmjQ1Dhuy9STjSfOiruKnsXQqctzUqCk4JDv1+vNgWcFq20bKJealQ3TUQMhx2kcOZdgroLyAWuh1eApD6U0dA/wc="
shrincs_block emptyTest := symRun {} [0xff5d7ee3#32] 0x1000#64 1
proof_archive 16089 "7RvbjtvG9X2/Yoo8LGnRAintrjbrKo5jeNOgduKugxjBYktQ5EiklhctOZS06wYoUKBI+lj0PUBRoC3Q977nU/wlPefMkBzqYu8mzQ2RbUjiXM6c+21oEfIs5wnzhMvTgBlxlF6yE/Y4C/gjwaKEGTO/czA4Mtm5vRyPD4MB5/13+r0LkxnhDFYW3ZnPhkyt2mPwx0jLhGYmXJzxCesue0ew5CUrBOwSmfDilWmHplO1vUi8mFYI9mvW+32/B7tGWQnonbC0Hjqhxa+//BMTFnsh+KxAdAvmwF8B4/9kQqJmRGMJKmUi5CmhemwzHhdcog3AYDmBYwwwKp7nvOD5nAfs/AIgSmivv/wjm1oAFNB+BhybAuiieTgZstE1wMj5OEo5e/31v1yruE7OytTNeZz5jCczcf0pB0zyccyIzwUDFoo8mkdebD10LULhxXXyQniCd/MWJripYK41LlPmsuF7OPD663/jiQt2Xm8SGX27M/8CpvzQSyecOPAroyUPs1vGgrXGHFPy58B+t/fO0YFk0IFj2/Bgso6UjZTzfVhzRMND5sJE6M05A3gnzLjNObhN5CVw6c9/Y9/8p5JOxULGynScxQGohCcYKhPpDM0UUTJj5zBm0Zj1QSQ+4z4ecvGAZQmfeHtqUZbG1+wcxmFgdO36XsELxiu1SmH0m//SSk8t5VaaCRfxcvmVO/aAfCsCVuII/aChC1YWUTpho7mUq5uNx6BGDLhSMYuheoF4th1BcPCMGvIdjlDCAa2lIwrY6osy5+w5at6SGV65BCKfeX4IekjKAGz+K/sYWInfz/NsBvYUMd+bsTRmaQ6rYbKyvZW9sJTj2NMI2Pb8SYoWXAi1Bb4QHFuEPOeobmJJviMVfClAWyOUReyNYPAFfsEIM4J+l6civ2aRSTgQyYwXsHbmRTkhAC7pIw1BwADOPEdJbnctMLndtRhp3ElzpPGSc3RbyCWEuhfwMXgPbxTzu7GuzYGT4R4jD/EK3UUbxhfs1RS0u+LaFxZ4i9df/QOGEGhKvxEiPlVo4cPeujvy42wkHRKsBb/z5OqTUhRRALiXswDxXWEwHGzWGxC4qGh+FMy91EffgAz9KPEmKGvQshP2MssD83bckEpzXWuIQZ8fQ/QwiVOXbMkSnV9GzFDhPs3h51N2hvx7gcO6Jm5i6hpL21oJAxp/tZgEllixUhkIkqVrf6HUC2l6XOZFlrOgT6pKOldvfxxGcfAI1dro3QPWPpU7WqMd8KFnNH6WLQqAA/54BnPAIKM7zaJUMQOYYDLJnQo8L7oxTyciBOdUaYP0VKi59TKKdzCB4c6/9mNetIKfPqHilhwiJZPDOFj9hFHnyNbCn2hY1+/R0sqcIRugZ7Jk8SZL1sA1DKUdhUAOGSlfPAdOGE+7QLXwLjkQCcNnzSOwB5MFHa9Vi1fAZKDfYu80K9W+WV6hpiQnGnkita1RJU8Y1+Up3iBPzZ+c5llyN59SCC8X38mzSAgo1imB/yl4GsmNlznEt+JnxA8fMk4hLbtA4I+CIEdChwpUNS/W5tMGRsy9nPRArHHr+2W8UHl9Ap9unGUzd6EEEPqt/B7M3Ud3fZfUX3r9CENtj5gY4fYMAT/NfMAxYP1tBqI2x+i+wQHjbnID0vkBHMoA0OPBzFlrpqoL1Lajw8P+IRmnWk0DEv4rTXW+IAFhgD9p62ITCWg10bDgOaWIldo050u8PRU2T+oAKnmIsK4Lpkc8jHQY4ijMVOkVx1SeJ16UYoZXB0VIu/HUTjM1ZHXKwtZLLaqJ1tItHCsR/7U4dlXJLA348tvUZsqhwpqVBKriC566GiGxblsbJ5+qduXoVU9uHSwrJt42pYTzk2hrPnlV1ZCPEiGjp4HW8hy4LR4Da/vMBlxMhQXKFaX5xqClQguJuZFlxwAA9xtNMhsEjMHg3spsxzka3Gv2DiqgWPgJdgrFnw9mUGAJqAXrgQzWp1USMWw0tyPXN5FPZhGYF1jbkiI8CBfUNRkoDtQZUZZq2iurFNDgLlQhWTpx60UurJvwlOdeHN3gIqIXqL5ii0iEAO8PLNQgRYDwe4QdFrMkBTfIYfKCBqm8DFGSESREB04P0ULd6fa6TrMiwGHa5ubALHB0YDbgpdBO0C6k8huja1komsxjI4Zui9SQtAr4BP5HOpokkhjJgh6UpDsCCHCKBuGhK9dEoH4ZK4FrfgaUSo672AUYgxCsWR753PJLyyutKJ1bfBkJ66a0JqWVlLKKVzRclkiE8lfSHdXHAf1NlojO6bT2jV6JP2Vxg4R0KTrhsPxxU7JJyZKyOYgKqSEzYNilIwLuY5Q5wXhEXuH1l19RNDLNrsi9tJD8ayAUb4HgrENo6vi6Ih+X5NMpDGsk0SKonlEforE7y+TKC+wIIPfY67/8XakzX3q+IPnMsA4GnhN7ifGF0LiOXQNA2rqsWa6gp+DpNkPPRgLUCWHOLdApaza3JnMrmQMApF11zShy4r6uQ3xFzmhK0vxsmJdwLLtuE98bkTfiLthcJkKVY5iycIoewUjmzK24bSQlTWjHzkCbKZPaaPVzsvoGMpDtl11SqslcE7GpzlFfwN9ukgF0QzanXNmgknPI+NrvGABG15VaMVA0WydRZjWI/5Np1PAwdlXoI+lsbm6iw1SGZNxsp9VEW1A4r/JLowpl37L54oZ0ifCs1bIIswXbFEcayoZvnL/vQChhFYMqBpJvtTSdt7CGVltcjGPrAwk4VH7lxnwswEG2HvPiom3OYd1gw3xhgxWHZGSzuWbAsnuIjuNUFyEYAdDj+ZEAO9Cag/UWYNvKoqFsNdTBoQoPZMqqOdg264WVWr5FsTD1rVEEDJktLH9hefB5hS5jH33GvnW5sOKFlS/2LYS9Lx1ADbxKC4EuMjGDvEGvW3gJ2DqqlNf1xgJUFg0fYhJEs40eAvhg6ro5uv02ZigP0qV4BktJ3eMMN5tyED/a8GsIoS6NFDPK9cTp9O4l/Aa5eQ42ils7m7QFDqItqtMbKwWrN49oc+scbXPe2pyvbr5p0bQZhc2wT1U3SILPFx479xxr5DQH6H1eOaUSpJtuzr2AUuEhS0ydzTn3z0pqfEMGZNSGfN8xt4hZ+zlbMB/+XaHv3Ecfuc8uFyxeAHL7JOd95i1IkOrEW3kVPFr5lRY+q76nwqOiX8uSkizNmPFbpMo5cjp1invaynDb0AdmnUutqKXmZ/HvDXrbG3P9VNnmMi4ddS5WkmVaRRCY3MpSKQSJdsxdvGh56NYnyMxOsA8VAuAzZsIqohtugTsTlSOv0hA5XXtdfUnjB9H3bvCDEoKxTo2p2GmbDBNbhaT6MqrMp+He73CxrBcQbRm5NtYLH26qFwxKXzu0zWzVDbeqHD5U7EZWzOs0DN0icAICKTL6DpJudTKA/F0j46fQyGg3JLBjF7T7BsfUNvghWhISjGpLYGdQWKu3uN3lu1Z36RzDR6+HH338GFxUfTOljq10/Nywl45tH1v45djmxVqT7efc+lDKq+5DqSkqO+bfV0sENnTUEW/tfkjJ3gcOd5zDn0b/Y0Mh6ItlqxgEOWBJMo5yoC4EmwhVwRFGk5BFwR7T82BDhuLqBQLjZauN3Dmw6ZbcZmPsHtfprPzrmCp47NW9ETjBmDb9xAx+2ssDG/7I7je+roH6MKX3J/Dm/kRxY66hMDX1lxrkQJPAebMZJDfJvHVF/4CIGs3dbAxnuyLDz2zsxsCD6KK5s5eJEdUW4ywHibiQlbp+lhay4MCLcRxJo9iSF+SwK454YalveUnupQH9kJCrnJ6YMPdickLSmrqfycche8FFOevOYi915RLQ4mrPOMcEnczwlH7WpjjXCEcs6Z49qysamRZcsxDCFwszVuUu6o2La2Dzce8ApRRet8I7iUqWuYqFtdgf6NnJtsk2AjdQCAPI9RNutjYgiG5IG4E86ZO7xITfeAWokGyhEQ9M6plJjmmwqrYbHVODQzeHly8qTr16JC92IWJNm+CKSjgNlRICd1AnWz5yyh41elkNz3FYE0ZjiTORQzGWJZaIZhYUPp4yxLAuoqXogRiX3h8qug4ZDm5qym+IlWQtA7s2l9qr0ns9BjEBSJ4yoGYamnVd2bzs89C1qC7YeOYDJZkWsl3QqkkOqeZKfvhdFcQCtlysaUld3uEReoWfeLOPgiWxJbyzGr2hJ6tYSzd267dQkLtRlgapF6Zbetv1/VaH5/0qTzEaf17IFwZUiNhbSSMhpaaG7xXUw9s6SpRzmG9YQFmHnlm42NGhQl7q+uZawnvL/EiBJIvTKnIZ2LXG0lTaNQY5kgM9a1J/9uTZJ2efux98/umTFyS6qBI/9peiiv/I+ki1leryr47ErSAJdb0Wdlei8kobicDcJnbDCcedW0T5QbugbDq6rTroeFP5g1q14baTwuauRFBvIexuOnc3nbubzrdl+nvsToHKUHY3rI2K3m3BTn4lP6Qkxq4S+vKwuS6oQ1w1Za6GuxXzQbMBy2jfZEodJi3Fm8zmFhMCwFrXZOcQf2SHuOuY7Domv4yOSeVHtWbtj+VG8QWQ4HYuE2Cs55G/EI+56iMb6e6SwV0yuEsGKXm6lQ+zt/kvzWHBEnxp7obnmQu25prfX9q381+73G2Xu+1yt2+Vu/1gXu+OWRr+pxI/zLKCo/Oq/+uZ/K+gjP5v8JCdAxL20radYHD8LvoxSz4dDvQnO3DqJ/jTl3Nqq+0c97Xp4+ODo+apZzdz3tFg7NPcBSEXZ17wMSQnt0BvcOA0cJxe3+736zOOAPEG2UFr7rh/dGzryDpAV4PsuLW439cOsXFjv0VnH4BpkPsDu2HR4FgyTFKmJCYJG+pS6HTaZMMzvvb0vBzFURGqITgQg4vtjMf20Rih4jq6wqg2wTwfN/N1RFMnu0rjT3RUGjM4HNA1xDje+x8="
shrincs_block chooseBlock := symRun {} (chooseCode.take 6) 0x1000#64 6
shrincs_block otherBlock := symRun {} [0x00020313#32] 0x1000#64 1
shrincs_block pastBlock := symRun {} [0x0a67fc63#32] 0x1000#64 1
proof_archive 3884 "nVfNjuNEEL7PUxRasXKUXuNkEmd2lh3EcgahXYk5jILVcdqJidP2utvezJyQkFYLJw7cV0JIgMSd+z5KnoSqbtuxk0kYmFEip+unq6u+qq89FxFIsdEvxULB5XO4wQd34zN3M8HPYExf9DT0p2d6KdJcrCFcpqkS4CxDuIQv0rn4XEO8BicL+6MLrwd8XnIZCpL0UCtDLeVmITyHSuMM8M+RxdpIFoJ2B9oDVa5BabRKVFd2bkQyQVG+JxpZUV65VWueJKghE9j++Bv44/H5GLbvfkeN3QLtoMmNhk9Rs4/WcGnst+9+AA2SgTTaF8b0lRaZojMqXJYox0WjDaDtyZw4QmefDNGdffx4iKseYM4khSISzBjtYhYwD+PB0C7is/902Ou4bM42mJjDOeTPqHSE41r4yaGwSiYK+4MjzicmQrKj6n+dCyXyUsx3eFD2pPj5Hu6YNf0SAXCHhmr3A2Ezu0X3S14KOIIJx4KGJK7mKwF+r7EDyN/Azfbtz/Ai1t+I0OXzeXAn8rQxnz4DseGhrjy7qpgBos8DH5zZLcxFGCPW6hDyQpJvdbt+WcggF0kaVph9gY8ryKMEw1SAyNR5XMY8QctEaCjJrKXpYkpcpV2dvtJcCzRx9qVZ6IqSJyjq19E+GXlP/Uf+qNcEtEDHx3Nsdn11uzZ7oNO2GoWqIKgdZTxHT063Zx4/fgwD2q8NlW5usdWYWqZvjJ5VG347eILAwOzhHlOjybMsua1rIF4HaRTo9CuuA/HayFW8ziCVqHNzzSo1q8DlvLuQRvhtvco0XwcYgPmRrsWC16eJ5Vxs8DzlMUjvDhEuuVyIvWFxdXUFA9QPHh69ycQ1w2VXLeNIv4wXS9II5nEZZOkbBFonRIWN342w21f/EmG/TrgNsZBRmszRmuOEwem3/enXTolmpU1cgA1Ao2kwrePAJtvVFruWvG7f/rKbM0d7yeYglt/h0WwKrvcPmZXmiGaOHcwuGlXeRTOqxt7o8NA08Y6DsgrXeBsNhiP6YdzhD8+o9KvZtN9ATeJmt0HIlcCWNTPbxmckH/42p+Jwg73B7thyCoWK5QIwl6bzMaMRBg7o1+wOdBqE/P+y9oDOb61pYCTCTJoTA7/JcYyD59KwSwErBivDLpN9dlnhf2EWi4YxKeDd/C52abZIpBiswQnWKE6wxqHjA+5oCx/AGkXLLXFHxqwDoouszR1ZC0sna0ygjiPsUBRPqX2ysvJveWH7/o+S+azhAoYcwLKSFqqmwzQ967qpOSVRjKpvphGjhmdYYLYoWYQ8EsDzKyr49v2fTXehB4mp6ARiipzEcnVAf4iYHtx4G8/zht754PzR+XDaOnZlymmpy24+Drcuu9UBtGiSK5WGJhBen4fvAsoPeDBFfOY7GjQRlzQBdkxYk9YJWkJkkHTnrGJK4vkknZmLJOJz2jOb1KVy9vRr7iwr7sRMdbizVdyATVgiAioMVtbVOZcKcrbfptSdo4Hn1U3Oqp3vh4EtYp22/AgMqs0W7Vq0n++BSTrTPJYUd8FWbLliOcsKpuI7gV8IznjD5EYzuuKwBVuLNZpRzmhInJ3G0oXFEvcnUejvY+kYkib3IOlhOMpFFEthK7DqD6ifDHWwvEqL00FXxpXeA1cBWVGDq8c+C+7JQO3qGNgaSFV4KiDonazGHVVjTXdTWw86a+O8uswFWUjs2mKwj5zOlOy5Bb4itNf86vY+Gl54LRLz2iRWValNYa1XA5rVxkVgjYPmiqgFtRQ4DwiCfOq8EOYC8OGvtu89KCzpPcjwQ/MiZDQ6zaCyJMa3oGdXzaWgvithkQxmm8sextK6O7SugxQ9ZbOZ4cLM8DqusxbTWgPBZKoDOgVdviKOyWAxFoVWzINZOsbG1N1V3oHeoywh37uF8UN7NJ7/wxZVnfH1zGzxDw=="
shrincs_block nextBase := symRun {} (loadNextCode.take 4) 0x1000#64 4
shrincs_block nextRead := symRun {} [0x00836803#32] 0x1000#64 1
shrincs_block nextValue := symRun {} (loadNextCode.drop 5) 0x1000#64 7
shrincs_block backHit := symRun {} [0xf01ff06f#32] 0x1000#64 1
shrincs_block backSkip := symRun {} [0xef1ff06f#32] 0x1000#64 1
proof_archive 25925 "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"
variable {start : Nat}
proof_archive 17924 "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"
section Scan
variable {d : FreshPlan} {fresh entry ret : Word}
open FreshPlan
proof_archive 13321 "7Vpbb9zGFX7XrxigSEJaDKHdKHIiVw3swC6CxokgpzFUY0Nwl7NLSrwtOSvtKm1QoEDg5KnoSx8DFAWS/oK+t/9Ev6TnnLlwyOVKa8cBgtSRpZAzZ85czjnfuQxFzIuKZ+y3VXGZ5DN/WoUZZ19WNTtkHye1YCd89ifmxPCqSFjEiiqZsZrx2t1h8J9TL8bQD2Ouv/2aTeIwn/HIZc455yW0Awd/Odxj18+/IZrn36umgWpSXGaStj6ueM2rCx4hdc0EcMqg6zHPHs4/XYg6iTh75kR+VAsP/vJaPMwjd0SkklMcAX3kfx6mCaxjbeUCVs4Oj9h4BeRxeMFZynNsiH140G01Lh7aIr9YiHIh/KE/1H3jYpFHqrcMK57r3kU+LdKI1aIoWSiIB9FCV8WnSc7Z9Xc/xH6JL0s8Xw9m9GDrAcPT8geuL6owr2EpExgnrK5h05XzpfBoq7EfhSL0swIW9UHgxX4FB6joZsyZLnIYvmRHv2FLl4GYvA+C6+/+BUP/82+W5KIq2BlLCxYnxK26ZM9wUXgMMxEHWVh+FC1HuBNFEZZlumKZoR5fBMX0k1AEosC/xTRIBXPGK30Qjx8+/vTkNHhw+tnDJ8iGDuMeKzI+C90RsamTrGRFDmzl3BnPghqklXJR5N60qMI0DfhcEtNAe/kwdCGoiy/DiUBVKeW+z1h8hhuHfnjGNd04k9zl2T1J9WxR8/sVD734bOS66uRpGlQvHClndndEx4BgUHSLvXw5Zhz64cDAsqYV56St9AA9oO5nsheeQDaH0Hj9zT/ZGbzGCbyesV8j1aE8PX/GBZgGcx4k4nM+8Ukc7GAf6Y9o5psobrWCmEzPluIRG34x3EfCapoCWTEWYZKjXgce/YCCYS/uZ0drDB3Zzi0602iFJSktCJKY0gYU3KTIa9mYF4Ja8iT1pmFa8wBGpwmvPfX/QFQL7oV5RA+jdTO9s6M1qyvNulhUE75Znh2skfATUssTOZRo4Szq2LWba9nWEUCqMCXl0xbeVJXqAGZxqydGdTPq49QiFPx+FFXQkhcR3x0cuD2tw/1G9IqR5B/n3RYDb4Nuj4JF2a5OlFZhpmtG3K5GjW03QAn/HAlpgGKoIRGfAPpre2ShH/OK+0nkbUMG4vOUf7ideBzWHBQZ8FLyhlOmow7ASgJYsaWw1sio2moGZH7bkrMikrz0IcDkoB83zn+R+gOvRdxQbRoAgvXUwxA3THPqXW9engjHKfegBy26jxSYjoF2Eo9snyOpwVqhW4CujF5S3X5qgGAqjGHO/mBvHwB3f+/9AwhXfmD0jniMDy5FM4ZmMBgqmveHbRrtOhRl5B+DDd6J/EfK1dKwYANfCnW6FP3uEJB2ZXlDS3cAQm5RBwfUoCIOLuhE4+xeYjgqVft92Ak7Ogs1Nhb5WVidf4batcWEl0UV1XIOA92Eq0EZJlVAIRSPlElOAII+BPS7L1iiyNg4FJP4ET5iD8zCL9AJAgYJ9uabb7Kvvvpq8CtwlUfY0htdOnU12YT3Ds8jE0g79PcTnEY77+vnf4bxiIzhJAbMe4LACcNWbG4igFMKYBQP2cQNz+OHuXCNqJDdFTB9zk49eEDFqXxeKxUDnfr6b8hMve/OSZnA2SRZIqjT0KoerZ27zSikU/OtujMQjz1ondMTChKZwO8SiI+gC5trv5ywI3X+sgECFAj8mb8cyIO2JnmAAvp9jUIDXKhWyhgi/4TYzul0nNXh4SnEt8Sux01b/O5nJH3QHsCNYxCm+FAs2TuwNpSVC0xxzQkeC26O1o/JxtJbQYoBrDDoY+/uMwwxBZxywCaAODVEmmoGphrwCAdkx0LumDYGr2vZyJUv6V5kr8JCFalKf2FnIHV/iFHfQuzuPjsbqdnN8R5A31OIH7Xrl6aIBjRnUs9ggxeo1+wyEaCRb1FMGK9YfsWuONDGJW6DQonJomLx9mEikYUyvlRRFRgSGI/uk8jfcgO6C0RzjB2tVEv3nHRDI+U8ZBKHyeJ6v0Vhp3LSxZixIqxEa1ozSJqMCplWTUBJSHKchrmvQ0taOq6iWXGxmGE4acxmd9A1N22TJCcD8vKUJm/BWDKet4fDvV34NcYkydE1ms2lxeS8VtE4oKJ6d0AfdRtyAUwBm4CWJJNAW12G7BlMNXI1p6uGSQWar5DtSFmN4guc41KhM4z261UGDCmsxL8Q1MnoiknnTz0yeaPYSUVGqFl+nYZjesBQmB5Ifir5lfGRiZQHVsxsPw+bOELLf2CrwsB2MErKrTYMjGzHRiteWhQqpUEskQFHMg3KoiZjGTWxLKCOP05Az650+PZBgL3SAEFL2KQAS5fAEaDbLnLulcKbeZkHq/JiWLEnDjwx3IPfgXSmMjWgfLOTMe4tB3sHe+tpo22hrnYbVOigbhWWWIAOMYdqdCx9dTXnQ8VD3JyF1tukoC9QXNhQPiD1PMGw7VUHg20TDFdwXsfhKi3g6GuGCH1s+c5mQ1K8iS6eSPufEyaS1NTRJjJL64t12qpmhXWVTEZuG+RtS6cE2VRu0st7JAQ+H3lN67Tdc08tKImkRrbD8uORObJKorBV+DJQWlxyym6hS9edUt42nXJRUT6ol6vzDjAQ5Y08jNtGHtAgGxUfkrzljAHoFkAVnESg9qqQMmQLLAEpWMZ0j8poVFUDoMExKG/0TGSDqup2U5nNToIo9cFlYUY160+mNMp5ugy6kYpw60Y+CJu387FKi5soFlVdVPI4TFZoVNwDBAM0apcqWzke4pQuYT717JqiFIR3/fVfmbHvMIpAlWScAAwsLQKs81S9s5eN3dSU8gyC1HFx2Q9gR2tgBy/G264tz9iqFU4P9+1F62pqfGZmzzxKdeVyEIlmBQCOsrSeDPZH4peJBnuBbPvTk4VQdv3tPxRHK8vEbXXUxkN9gVAJIH4kiayk3XhaC70+jMMklxcNf2AOlRw7iUqrfrslgml3Fii77xyen5UV1d5XHgW4oK2u1HRcjS1CA9drMZ26auiJ8nSN36Sz2y5aQxWuJKwqQBqcvi+Z/dkmsTproQU8wIPgEa5NpjByhbiSdjKjQ9x3902hYYtMzGnnTu42mUxVFFlfGhOaDEbJbL1wgHvHTVCcCw8Q/00YHa5MXWil28xKe+zO7EIMmxemniediP4pUfXx0seoQsUBJzrLwxQbZd5SCrnmsRLLY0Xi/gwVCNZPg3Ab9RvvYYmgq1XHsN+nlIsyRLFmf5tVyqqqHQxeiXZtf+fXe9/1QvrZVk0VBNnCxNOQZ2Gk7/wO1/XuvquU2ORqrqVRwdr+VKkX/4Eg7NJbNzcifeisHpbbXiuTOixQc3tsqc90xO0H4kpsljba2MiMZSzGmWJ1ZW15pNazCs9KGAPUGSsxibPxngpEcROgb6hRWLG3rn7rCrenCpEYAa1b6/+Lla5B/2YLfUVm+bJGZXz0GqAaSfUpKxzDtlD/8iiPS6qTK9BnUgGB+cQ5pBYmvWcVJp9P8PlRqwwsBV42MsQU+79/p3HrRWPmdMrK6ksOnPqwUwjuKQNrBTgORfxRfiH3dWXPgFNr5rjLK3/Qy/MKsEbx1EpBldkJw23jdh+xsjaV10b20WIikiLHzhnPOUR7yRVlckRJBUyg+yODQBnnl0LH/VErxoRw/DA4iXXtVldyVGEBgmhZnDLwA6SBiuowfL9nZ+aGSB2JrPc4nxUleAuIr0WVXEDySRB2IcFoEzutC/UkzLHa1vj7Di6UEwkKHxfF+aIEO7Qg5EVAhzlnRZKvUffCjuSuoMcpJ7t3h24HfmTjNgCkbsE10xdCICeSjQAwqkl+XJGxsfm4gsrSeCOBdc14AS8Zad/wCyp6jpHD2DAc4/bHu+/dkUTrxTLnpH0RI+3/kO5xVnTxcuKtX4uosc2Vzm0XOlhFhQZ1UVJOFAPCmcONNzjuBuvtvcYxLC+plDU554DRxSXIvV7/XMCFUxsbgCAlse9s7urjWwAbgVsht/BAvdYgj0y5gIqdaL24ALqP8se8Ok85ZtepH4q30Eu4VHXMgOlAlzPt2d6BDlzUx8Vee5hmnHQG7JsBg94BoD9I2Ro0xFuUbq1SfnIG6mEdoz4VrFa3p32/hwMcAm4JK9pt4g3TLXcHeob5ohBhZ5EHPaPmMIFMxtvE7ww6RioTGvXBCmWeh+x+VYG4pM8mtHX0pYx1aVWrL1+kA0hholO6OshPOCgHhqVK/dkJc1oH7lMdl70B1rhj38W1cH+7kMA5hRjsnMN2ARRKAtUVQqq6qXO1v9Csh3d3nbv7dzJII8B/m4qP6/bc41n3d2361pWb0Na5K2/9v+96OMvuGh/XuQCsm9s/6y7PIj+yzf2G1dx6UerM324Pd+muEM4xqiBvmeON4sZ0x3wAOVj/OLJ9rTbcuaFuovMhHG2uLxZUAGq7MTvhi2XwHbQzmZtiN+PLeiI4t8lTTB7Bt84kiDT6cTxa2QhX+YhkCd4KfBQ4JXBEUbjhzorutMC0pO+Z61C0xpjTytjIWahoh7U7LvFAzCdR8opUYzfAMn0OyhQqErARYEkAUtAiAcNc0qqA+um5j9X6BOJBuiM0sWyw9oPNbis0pnW2o2P5BRgIOfKo0o8JlpfiZ1l4eFYX5GKydy10eh0yvQ6ZXodMr0Om1yHTTxIyBfZnT7/giEg5uLWEHJzLVmEHuXPLu6+577iUFQjttdmr8Mzr/pVtLkD9Dw=="
end Scan
proof_archive 730 "bVLNSsNAEL73KQZESBvRyU/bbaUXqzfRk16KlN3spAmkiSQrRMS7vofge/VJnKRpErVz2u/75n9WUwiBTHWspaECLFIwhztphjBfAJbSQzawQYxYunAmw4GJKMtp24taKwqZgrcm9h2siF+kbNcfpbD7/ALF+QbA1qvFumjkHquqwuoVXtIwS3RPuYRsSxt5rH7xLAMCK8m4KpZTrHuu8hLXtaL4TzNYzgQFiEd7OhXAg8Pu45v9tGpT/XKq5eOjYBnu69djcP5/gzC3n0Tz7rNcU77MNHGPt3FhwLqKzSMF4Ln1CVbsjSWi8EkK78Rzzxg5jIIWuegrhTVqnH2pPecgo8fvDvFFlZoe0EQJpfqh3PzYa+XQnY07Z5RiMmsTsYkOhWNXdnFsgdNL6/vMUMjEE9g2KGmC6KGQKqF6dKZWdZgWOJkevJb31zfrIstNe/J6WeuE0o2pPli7u/OGWoCDbrW1PEwGPw=="
shrincs_block orderLoad := symRun {} (orderCode.take 3) 0x1000#64 3
shrincs_block orderSetup := symRun {} ((orderCode.drop 3).take 10) 0x1000#64 10
proof_archive 10258 "3VrvbtzGEf/up1ggaED6tsQd7yTLsuRAdqQ2qh0bVhQhNVRij9w7UuKRFMn7IwUJChQI0nzqGwQoCjR9gn7vo/hJOjO7JJe8k2zV+VTL0pH7Z3ZndmZ+M7NXhjLN5YyleSBzL05FwKzQZ7vseRrIg5JFM5b5qhdbbOjNoLdwoHUfuuwHDP5ZYQSNEdtjO+4IxuTpkgZNZflGTpmzegyDz5hVlKKUB0GQs8jWM7Myh6GWXJW58MszWGnowkCc+hL2ZbVn9XZs22Z92ynTL0UJROVY0/GTEuj46TwpYdtFey0YmOhxsSjKam+bFhi6tq0264skiALoKWCV3s7DC+jYJSLvfvwLKzk7KWVWoIQKNoSfEtr/ycpKMr2BSw0ggOJ1LguZL2TA3jord8Dhj4t/ts5hLs0jurC9dz/+mWUcqOjtZUCr3mtm6yVquboD2qscGzTM7i3qTtamubexyHb32fgaKIViIVkcJZddXbBqZXBKcSnZsJnDWBHNMsHmRZRM9SynmI8ZaFQfJGSNr1kg/Qj0qFohnyc4vbievZknXi7jVGvbC1TFfBKrPRQM1M4yFmFpEl+zt29kMY9LJx3H0bTg9UQH5M1fYaMj4lg/hWkcFByP2ZELEfND9QG6ys94rQJcS1H4viyKr0UcBTwXyVSqx5eHL1+9+cZ79s1Xhyf8WZrGDojQk1demc8lV8xVr/DJn0Xl19JX6uqJIKjIt9rTCfw9p550JqcCpZPLSZRI9u7nXzwOQuLjhZKOl/l9PIaBy0+uZye4beDWVDEUWsE8PgHRemz/KTbwzzz1/93P/wLiIBRvmoq46MqzJlmm9OkplelIFlqOoliiPlVSfBYlrzJToJpP2DZxh7x3bHKH39Hpju7qHboorf/8m+VL9vbdD39j4EWU/ESWAR9aunAO6cRTMpZXDa9vT+vNIk9/iJLAmeTpDL0PP+uQBsfCtVv5lZbQC8gVODyG/uhBICfax8bpGO0BFHvqrNBRbMPvoI9/8G0wxD+P0Hdgm4uv7uj8QandeG3QHiwoV8wSKLFdhsvalbOlNuU2bO26wYHsMVO3K1fXX4lhH/59sj1iPWYpek+fPmXg5vf29tD61z1J4xFQiPps7hbbPJmAeba2wMDBh9GDSqBnvFmDwzynCKNJ+UJOkELT8CaahtjiBdHCy9IlLk1GVctIQZ2WTwHMvxR+CLZGCg8CWdXyUiJQDu9ElvMMtd8pyso6wMxWtuFVh2xfq31XbEXLZbflV8nqQ82w3snddoiMKxXTMoej8/x0NgOn4HWEUSDJ+wE/wFsLwYsNoPRe7VoH0sEA/69DaX8DljYW83EgOmCffvop+/777wd4XLTg1vZmQB30ob+/muDZ9tfoDFSn+1h3bpg/NPC61fEI567htF5uy72VojvcaIBdQiMi3wL3AqS+GXtJwwhHrDaIDxkIwEBxWwFzmUeLSMRAOJYlWyDRu2yma1CZTwoLPWgqSrV+O+o/3objsOtIIQO6bFGrxJZL3FSomE4mChXZaDDcZtAL26+mTlMcS1rmgNu5ELGXC9gGzIH27R3Q04rRiSz90EPPA8SGIPv+aASyl5NPhkQSuMsWEH5CSFDgexeqUai6d5pq1O0CMX7gLxhO/ayaFToDNvghhhyK3R54hmlyuCplEoBpbe+AADxSBPKuC27YtyiK1D9/opkHQop/kNxaGPpBwAJngsep1e7ugIMGRUmZpyxnYU6vygFZKHGlix4IaoEeiNRIjZZXTxgoGMTl+RPt7GvTPicUyG0t8srCp0gA5RqiXMOcWS8i0LGZnIGLSwoEF3iGQaFNGtSI1EKZ9kaoWh2zv1umBvSD0mHQl6QQuSUS15ILmdAAEjfoVOg7rjOoCa5FgUUIGZK15aqN1NkMuB0MElCicIgKttr60LZ7zxSyiWtwHJWSWt2YwMNoCZDV7oBADgaZJ/dEga3t3na/cuemH4cfQD0AltfPWQv+HplitzsJRwgWycgGFRnwTiAFZjljUeDH8cGLN0Ckrwj1abpCoQ326z5G++33g53+9qPKfgtSPDyUMLvFcmzDvuuNYaAAcogSkV8jn0jo9l1VFqN2fy85sMYE6sU4KHOaXx/k0/lMJqVOS6DxgLIULlfS/yIpyvxZzs1oBtfFuKFxIAO3iQuUQyQYALkDh5ZqAX8Wg/48AHpzH3RCsjMRlZjSbQqXIgg6USdAg+GtjPAZEyN4kTgcDZO9PkxKHS6cVm00YZe9ztOMLUOZS+j/yGpAMHRAPDk4FqBFQfudNQHAnlgm0zKE0WAggpjLL8GlwdiGFnHizET2RQARYy592BYDRsmzFJnwweSNpXvu6GFNmb376z+wbzz3LwEb0SXkKVj4LmsPcR+CFBFAIypPYGB0bAiKs2PnyzQAVEZgpwDnAh5/ZMccHvYaYgr5j03SeDxV6HAKXMfgtF7DDFgAxx7kOSta8YPJuq1GKb28V83EpNLbeVhtqfE6WqmcTFxT3elbUzO+Y982qvQduB0MyrUWgoshpnAALHSqFQvyTtS3w6uc4sH2Ybf2O+rX1SdUQL0+TTJP3RCq5RuU+6tgTPFfFQhqYlEMg1ySeWR3a2LN9svO9tsecKF0iSycohYKk7JYJN6C2iAoqcszENfAJh7paFRpmt4+zgWsG8AT7Au8vQakdFyKKMFg5ZgnAU8veSw5JFBF7nPMRSEEIQBzUBPrUDG6QR1vqVWjv43nUoMhVtxFtfnpBzpOh8on7fEI3RcsvED0rpGbxjmzDNA8vaRue62oRIPJEjQ1LyYExvgB7CsJcPm6uESWhsyQlep8VEm0TDNvDJ4hKJwBBRk4uJoocFajy54ycotKVbUio/gRSzaUbFTcFzroVGr9xrEmK5nN9cbgE1fn7RMx6jW6HHHGScc9Y1njEcBL+fXQATeqZum0WrvAJ0TlA2nQHEVFhWl4IGa84d9GpI48QKfqY7wfC+2qyFkekUeJWFIBDdZIDGPlbfeb2NyqjJNj/rSDVnreUMRouF1nUWFvU5pVAbAu0vZ6kNmICQakBiq+QkoyuAUVfyVE1LgEowuFYR+IS/MskzkhSQUVp5xNQBdGO10qF5gbImCG6Bkg9qNPAN7OuFPcDuwzSnzEqFNlh9CoHFNnrRYsoWFJEXTqBCMFGmEwUE7crM0bCTAMqXLgnvvwtAYSzDaCyCeZqqX3WNXLddTwexFPligXq03lwrabsOEUQp6FzAuqpHwOdPq9QTc4nif/y8XInZh2J15YxUzEOIDgG4YM+u52v4G699+vvAc0zRIMS1pFmAR+VAkmoaVPjqLSKdK8fJ4CJxbFKnZvsIWfvZ1WXYK4vzXMva2IQ+bYLuJAnHF49WpeFlEgdW6j3UBkArOeVNsiguvHA6uIWxHdb3aq6kkbUQcfA8Q0kRDogyGKXuo1ZaImmsAVYmTZKqLuM/dPYGgwUmUzG/EfKxD/ZwFAw6cvuB9zf64ZuzesN5TmHIGcZ3M+nfPZnAo4eD0QBStN3LhGBWcBHgGMGo2VILkCVYVuJuElpwosz5Z8uuSzJc8FF3zMi1iM+SQWUx4UJcdsk8tZVl6r1dSFkVHAhSWzOeVQLQboULAcQuGuLm2z5ebqKKnrbGnUD2ZzTAZVbe8IuzeDTq2XmMIfVUe931UTnd0endfFOYnG8zv4W9dV6xpqC36OGjrKc/38S12J5M2TiHnF/IYHJ0piQzr4nt/xrsIvpdWgOIh6hRjH8oW4TuflHVlTXbRtsVDbzwZefHEfJrqbjj+MCRVNoHVTaDpLoc0qsWVpq4KaRz9glVQ/q08VvX8L/FSdtm+z568+P/RU937nznfYZ4/cTbe+cxLiGr2tbZuNRemHSsjYuU50MGKDrQ7RxpJu+CVdl2Y5BAY8u+EQhkPgwQtwphxLJ5wCI06xDp/e8NkNj1aGPdH6xI+ndknQT/zpXVMQt8+OMDVG5SXFsOgM/Lmtn4xouKpZNgFvEugilGBv48m5zbIlw4K0LkzFE/ACOkTWPKKbgXGCjRn6BIY+QdOlgxyoDxC21Z1a2TE4KZQuFqxuHQOuo9ouOBxGvkapReWrLaUWaxF+fbRyFZWNJ9Q1RXRMN7XBr1WjzRjgpq7oTedVIX1p7rX1fBelZbXL6U11BErBVc3Y3qSY8gpIqgLJERxvq1gCTH2VZg5oEgQaHnZUkcaxhm15pcrVGOmiwukgXMXV0YqRUtY2gDGG1dC3TWw9NnwmIZ7GukkUlwgwki7xqiAiwkBxn5TU8zFEi6kcrXSJtlStbF5VeNyyEKm0lAhC6srnPKke8UAb10OS9NNkmh/kU2ZBVmdWMbEwTzGfqVt0/4E3Aij2KT1hblv5PVO70EDphZutSorUDPPwIp2koL/ioEfpI6a4obkMUPcAWmyop4Y3MJeAw8FH8AN1wq2S3oyBn1d1fCU6a3YDjZ8Z8Eh3it0vUhgBK6fdTNIcv3VR3VCoRrxCwJYkivlExIX0gEIcwRzNjn5V3y7BSwd8oBNF+Hn309+bL42YXyqgDM6Z5GIm/0jp6T67sbWjv6mK0Te3F6Mre0k03NdlsAoh1GWWrS8gWNtHvO8MbGURRib9PAU+ZfneXBprGZAfn+AzZsVoj8/DKA7WC8k5wguMd8C29nq7DHwkPGIYky4pMVZ9ptEJHZlXqTO9656BY+ayVW7WjACUh2RI+FGpis8T9ILteTTOiiaU440GLoMMM4H8T8K5s4H9sEsCv/iE0vBjKfIjvBbq5ONtDqrdL3XCp4rI4KF4Kwe0WsvY5MLUNomC++C/"
section Children
variable {A B : PSt} {a b : Top.Child} {q : List (Nat × Nat)} {F : List PEnt}
proof_archive 4247 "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"
end Children
def tipIndices : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x000bb023#32,0x00100313#32,0x006bb423#32,0x00200313#32,0x006bb823#32,
  0x00300313#32,0x006bbc23#32,0x00400313#32,0x026bb023#32,0x028b8b13#32,0x0364b023#32]
shrincs_block tipRow := symRun {} (tipIndices.take 3) 0x1000#64 3
shrincs_block tipBase := symRun {} ((tipIndices.drop 3).take 5) 0x1000#64 5
shrincs_block tipStores := symRun {} ((tipIndices.drop 8).take 11) 0x1000#64 11
proof_archive 4610 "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"
shrincs_block whichChild := symRun {} [0x19c00313#32,0x04646863#32] 0x1000#64 2
proof_archive 5204 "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"
section Arrange
variable {a b : Top.Child} {tl tr : Bool}
def arrangeCode : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x01800def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x00800def#32,0x19c0006f#32] ++
  orderCode ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode
theorem arrange_length : arrangeCode.length = 124 := rfl
shrincs_block toFirst := symRun {} (arrangeCode.take 2) 0x1000#64 2
shrincs_block toSecond := symRun {} ((arrangeCode.drop 3).take 3) 0x1000#64 3
shrincs_block pastSort := symRun {} [0x19c0006f#32] 0x1000#64 1
shrincs_block toParent := symRun {} ((arrangeCode.drop 110).take 7) 0x1000#64 7
shrincs_block limits := symRun {} ((arrangeCode.drop 117).take 4) 0x1000#64 4
proof_archive 24751 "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"
variable {w : BitVec 32}
theorem queue_arrange (hc : CodeAt im pc (queueCode w)) : CodeAt im pc arrangeCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 124 (by change _ ≤ 165; decide)
shrincs_block queueChoice := symRun {} [0x00100313#32,0x00641463#32] 0x1000#64 2
proof_archive 3470 "pVbLbttGFN3nK26RDVmxhF5WFRdu4QRZJGjaPIpkYRgERQ7JcfkyZ2hJKAoUKBCkuy66z6ZA2y/ovp+iL+m5M6QkO1aDJhYszdyZOff90JmoGlHQadOEZSpif4HfKCMni+iYHlSxONUkC6ojci5b0Qom0dJ1caPGDeXj5ATHg+m9mXuH8OdkoPd4pEhSQTon3VBIC5eOzaXNm59Je/RCi1oxvqIxPhr0P0hbTEcmeHtCI9KZKJnF0XBKIlfCrucu3zZoRM9Fqp42QonmCkzP/NXsHJgWz9m8+YlqD7ip0E+gbA1Utd0YmJ3A+rrAdHxCizW4ZOGVoFyW31+zi9NpTmfD1XA4Gg4no8ndydjj3Ww6ms54dw4QI6d956t2QbDvaDyFzs5iTVHGvCmgzS+/02h29AXFIpKxcHu+TVuyIGpdPG/LoBF5FZF1R1bJCOdJbmVTBLfoRl7JMMfjXGgohJd7l32YyVfa19ULHWqBJ87N0zryxVWY42hATq/iZ9Phvdnd2dTdSpXCFIcMD54v1oXhAMj9OyyrogAgjUhkKWjz9k/tQUPvq8BLvQSqBnTyJd/zMn9RtWWsPNzJ/Ew0wpex162aatkvF6ESm7d/ecbKoAdFBfn6134m0ww7HJBj8YMtDxcYuUi0b57ccmww8RgY2o+qMm1uB4ml0rKMNJawnRFT5eGCf6Kw5B94lJmFiu+wyD12JsLYKH5B2QVDZr4sY3hDGcqNoygXYWP2UBkIXfRwvpiohkvIX83pE+QO/GXTZzoaznlj8gebKXuS3Wu9u3UuUiPo/ZtJduM1K/ZH4tIk/x63jtnm9W9d1vaJA4cs6Wznvc3rX+m+1C9FhBD8JtSBLC+8xVVQJbyxpCoJcm1SoypEGrrnFifhmF6sgwi2U1Qhdo4tM5D/+dvwkUlQV+bMw7KEcIyiZFHTmbj0QD/v0MQqjDSBsUknsEy4ysEWxjzExcYy3CEzXIfMTD4IeQ7kuUGORUJPQh1lj1tgwBGkwwYWhVKvqiZGiV1iaU1Fk7FrqwhXTiB6XCJQTh6VSjdtpGVV0pLrGgxGjoku/Dw+/RrOGfID19Y5W0YHSqblw5UWZTwe8SleWuZ39M2OULCIwQXL+MM1AX98f5ewDcG8Pd7Tdafq8n80khHqchJy/Nrv/2wnE3xs+f/Y1tB1mO+q2n9eVfpRWbca6nYKxBNINVwlR+PhcEihP6IF/kN/7I+x4m+9zYRqoUNZcr1rTb2rWy9tvaL1shaZ3OWa7b8wbFbfof2QRsicU6ipbq9BcSwgFLwwjpsOhe3dJ2oiYHQmOl3zMYQAOKYDzRA0XJBbwLq+BnPFgbWt8BVcAFfLMmzWbF1cPBBcfei1vhL66YPOPu5eGbCpso/mFaKomvVpk7aFKLV6aeomiKcRap/yxEpEJsDvN96TMMrQLWxHUabuwID7CWdqM7CoF4FNsu3cqLrQZRshLcJpdKu05goaJJS1xoMRHEtEw8op4Oi0HGH+gD3ZGc5Udq7VDWVcqtOWV+xgW+dbdKBKG3tvO0jXP3pCt+XC/k4iylKLRlbNRw1nMsfB2Awa0n3frOYsE871BGogqg8nmzMeOJP5pybe0UzLVGeDEYsB+tHkXbreyyu9FXI2G96SsHUoG6b0Ods9Q34+vPy21dxUyQmtCq8aqYXVApnoY5KxTFn63c69AfWMTXd48PvwrO27T9fDtsl7eJQ0U+2C6+T9Vuax8eeB2fFzmszfOzzuZNfeghG9Wnup9grtxWhYvfytbw6tTHVLy6RTouvTSKQgVKqKrA76UALsWLQdJbVdvJOoj3KTHVk3WjGppqrVTHQKbTd9MXIKlCa3l9b0TNSBPH62jXcH4xCPyJxa77ZLc9ncGwx4SB/di24M6TM7pHsG5pyv7XKJQbeJaKACcxh0cXWYt822G6Lubrt9ZJ7QZDZjJ/BE8C8="
variable {leave : BitVec 32}
theorem child_queue_link (hc : CodeAt im pc (childQueueCode leave w)) :
    CodeAt im pc childCode ∧ CodeAt im (pc+804) (queueCode w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 198 (by change _ ≤ 366; decide)
  · exact CodeAt.sub hc 201 165 (by change _ ≤ 366; decide)
shrincs_block tipReturn := symRun {} [0x19c00313#32,0x00646463#32] 0x1000#64 2
proof_archive 4299 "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"
variable {F : List PEnt}
proof_archive 5397 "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"
variable {base sp : Word} {A B : PSt}
proof_archive 1775 "fVTNbtQwEL7zFHNMqBXtTytBpSJRegEJCbXcI8fxJqZ2HOwJu3vmAi/AlQsS8AY8zz4JYzu73bSFXWnj7HzfeOabH2ylddKAsxbLlbOmFK3StZMdZK2Ac3hla/kSQRnoBWQfBznI8Bes85wQPSF8QZYLMudPgD7Zh8GEv99yFO2bcA7Eint5cjY7zYkImW95LwnT4k08LYlffLCqAwMdaHCjK1VH/43Ea9lAsXlGuDnxsdJTwzxYZpvTGX1Gbi19iL9eFmj74orenOrROg8etp6c1Bw5Ad5x5a7C0fdgnWrITAEAL+ZQFfPRmeBRCtNribImyAJeAicnorpnWMIlVDmcR97uy2dAuGVwg7L3QUQPt/RFsvyk5+7rD+DO8a6Rl0prmIM5WQZbZMPD2PA4tiPge0rxmkr4uusHpHId6V0vSdTZZnW2IG0OVF4sigWdwi/C+QVUW3JlK+RUhN33X6jZWu++/w4mwYs1V6i6ZgpxbO32kOoI0vJPErRcRb9rXTiJvIEstlgUPfwUEZBVW6ilULXM8z2T8mwT1f2DmhCPcu3aU0GuwyNVPlYbsml3kdDPYRbuSJ24+/YHQr8U80mG2rJWsZKZmpFjOpRMO+b2SYfLpnjBnGDlwWyNTxfsw/OyTy0pO3RbWJwsTp9SRQrpSY6uwTZ2xMG+PBRm5K8UCQMPGYunxBG850IhuR2LRug7qvx4fHMYuKMwTp89cDA2lte8Kju5IblVcLvIj3U/PkeCNbLhE00G1jE3dKx3SkjWD6wZmBkY36sYaeMMlASEjId7wmxVMf183DrlCIJW5ECLR1toFZgaaEmEfUDVSE2XuoOkHlPItAupFUh0X2pqTRHeya+7Z3DJMO1y1ljWIDPInOT1diwuBVOYsOHKuO5oVcZnP0zIRprQOZ5VUtv1XV+EVcuNjF4qO3S1T40dhE4LJw4AUowrkoSGf0C4eAGZQejzFDC9DMkS219uuMBwZ+hS0nEEUfBUolgWRsasQSgnk7N3ljXD45YYmEcubnMWY4t/UGajPeVIKVVBjsdnO81lFCFlVIZsop4RG3bc6P2+qwez/j9fEZycHfQk1Q+Ve/IX"
section Heads
proof_archive 3062 "lVbNbttGEL77KQbohYwJQpRlWU6aBs4fEiBujASuD4ZAUOJSpLQkZe7Kkp0WKFCgyLFvkGPbJ+i9j+In6Te7oiTKdhrLFrXcmfl2/vbbjUVCqYhi9aKMBT1+SgNFQa9HQXsnXopOopge04+RZnFrkbT4Y6QyKyaqIWsf1jK2/CBGigXnGPiLfc9fdPE9wLfd48chHnut/o5ORVmJ3DoSjiItyEmHAGanjjRlOU2HazddSKeQKh+zTyFy6fEO4XPz+TfSHn3UYqrYCKHgT2P+T9JW2ckS2I2EhksEnzDV+q7bIbhQAGm30yMhlTBDlw0NMBGHclIJJapLEdN5H9gW9+bzrzT1AA/MY8QwBaJav3BGr4CRRpfC5Gs7KqdOuLvSJarmdH7z+x/0PNM/iaEfxXF4LaoS+v0nJBbRUC9BfDUbEFLVQpzO4IpiMcyQIIBUIskKQTdf/go9dZV/mBVhJWQ5pFy131CVSOuNIqRSV9llFknvWeh9vMo/ahTArxoBs76i0EtmBYX09AeeuPny9451dWWkS/Mbwk+IYpXlUyoLeUXnvCowlffKF5eRZPGG9EU+fT81Am8gLsIsSUJxwTqDq3AYKaHo2tT7Vt2g8u8/xocsCacl9Lx6sMrU4NJGDq9anPFOr2FVANBYmcH9VltdqtBkD+tSNJQp7ieEOROEolYQn5VV/AtU53WA3DfORqhd2kWDdDrdg06ndbB30Drc3w+6rR6id4FrwCywk4pmlvYC2KbyyCpBmdesdQPovp9881IcTtuabKLs3UbZa30V5t6tGvB/Y7PiwW/NvbciluUOXG5Q3WyORq/c5U6wz9v+Tvtu0/7OrOwftu+1RwIaAF9LyAbCXUwCtpou62YpqhEXM9XSmGrVb113jcZrmQUM8d3BXeAYpSmdP6lH4l5CcyxvWlI7REENqzW5ytT5AWQVbLEVm6oqFJdWyqxSb1oApHte2vbSAOzkeiY5/89q+F19Vwx3e5UHE15wB+NFS/kWtfdpprJitKadMkkM7VCnZVvNHFPw0Jyub5hlsOuQ/ONomCJ5xg9k/jWm3mWo0smrQuO9WFBuj2guxY5tswV9T8XCo+eRHqbHUTV5Z05ytTzRnTURnTGrmDvAbu+Rs9gNXHwQNh/5zlzSa2Dl7oobjX04EeDGT6e1J9BlhsPrPesVdLrkE3EBLfZwjOdnOt3YDuyKUYcjY9fdPGa3RDXHbK2m16utWjsr4tlQZyXPjUQhqkhm11yHguaZTqHxMxWZ5H6wHWanhmWh4OIpZSlE9shetXDqBzhJbbPYdkFUY5MKPxd5yMahEjLpGwWLC6DUb5PD7TehdGJWvMDQadqVSYgxOjSduO7qonVWZRqH5Fax6XxdO2+jioUpo2dT5tWJy93mRQx9iIufE5kWqybYLorEAA3m59H0bbwgpxJDHF6UROAN1xwQYyiP0VuvfSmKkU7rSvAZ1GwqMdhtdx6Nd4Oua2qJKXgGcOi8BAYii2ZSu77M2NnmPYoPS5CiH/hyznUwjGD2lt1E6dhdqfKReK/PW6vBj005I99yaOOWZnb7uakPK+HKEuL3lRT5Mx689NJxf0kYqehTxByK93Kgo6zgTpGlJ7XHrcKoRrjBINYV73lZSt/4wwvoaib4smImPDk3sLIkqeuV5NHy7jQrklLGdIYhWmdUUcCL52IU7fwH"
variable {nx : Nat}
proof_archive 4954 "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"
shrincs_block tableCursor := symRun {} (tablesCode.take 2) 0x1000#64 2
shrincs_block headSpan := symRun {} ((tablesCode.drop 2).take 5) 0x1000#64 5
shrincs_block markSpan := symRun {} ((tablesCode.drop 10).take 5) 0x1000#64 5
shrincs_block linkSpan := symRun {} ((tablesCode.drop 18).take 9) 0x1000#64 9
proof_archive 17564 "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"
end Heads
end Arrange
section RowsLoop
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt}
variable {y : Nat} {U J : List Nat} {remaining : Nat}
def rowArgs : List (BitVec 32) := [
  0x0084e583#32,0x00f29837#32,0x00f00337#32,0x00361293#32,
  0x005302b3#32,0x0002b283#32,0x00f3ecb7#32]
def rowMarks (on : Bool) :=
  rowArgs ++ [(if on then 0xfff00d93#32 else 0x00000d93#32)] ++ batchRowMarkCode
shrincs_block rowArgsB := symRun {} rowArgs 0x1000#64 7
shrincs_block rowOnB := symRun {} [0xfff00d93#32] 0x1000#64 1
shrincs_block rowOffB := symRun {} [0x00000d93#32] 0x1000#64 1
proof_archive 5253 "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"
shrincs_block skipExit := symRun {} [0x0080006f#32] 0x1000#64 1
shrincs_block leaveRows := symRun {} [0x2780006f#32] 0x1000#64 1
shrincs_block markInc := symRun {} [0x008c8c93#32] 0x1000#64 1
proof_archive 28017 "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"
shrincs_block rowLoad := symRun {} (rowsSetup.take 9) 0x1000#64 9
shrincs_block rowPtrs := symRun {} ((rowsSetup.drop 9).take 8) 0x1000#64 8
shrincs_block rowTargets := symRun {} (rowsSetup.drop 18) 0x1000#64 2
proof_archive 6279 "1VjdrtvGEb73UywQxCCjLSFSiqzj2A2ODbtIa8eGncYIDk4JilyJtPln7urnFIFRoECRy75BLts+Qe/7KH6SfrO7pEgd6diGe1PLR9TOzs7szM58M0uViqoRBWuqbZhXUcKcNGZ32cMqEeeKZQWrY5qTL4Va1y5ma8xKD9T7mHJvMfxz0gzEjN1jUz8AD/g100qoF2LFvN0ZmF8xR6pIifMkaVjm2pV5VmQKzI7YqSaK1auqSSYBWGnxU+zLOVznsrHrqer7SEFoHNVWUFytSxKkn9i5HC4Db2k5a9V8gsLR/EClWLjsrpb0/pe/MsXZSyVqSZ6S7AwfBfo/mGo9NJrMiKAXMAZ3yOeNkKLZiIRdeLsJ93b+mL4C+rpDX2f4CogW+PRFLMHsEuJVT5Lz/pe/sJpDkd13DXWdETgps4vuCCbttBkGfk9Wj80/G/L540NBoHycpOCAb3pN0h1wXJMf0E79ydfHpQYzHUo492vrxnqmvEb3NV0s2N37bHEFkWm0ESzPyjeHce50ge6p6I1gZ65Zw2RW1BFby6xc2RWeXC8YMmWME3fAkYg4S4TbSm/WJS2VV8WLdRk2Iq90Fj2hBGuWudEuGZLJ0VtiWgWryvyKXbwQcp0rr1rk2Upyu8xD1PBnRPKiPLe/0ipPJKdA9cQmyvkj88AS/op3QcytG6M4FlL+GOVZwpuoXAnz8+mjp89e/BQ++OmHRy/5g6rKvahMQvE2VM1acGNYO8STP8jUjyI2+RBGSdKKH9CrJb4v9UxViFVEnmnEMisFe//rP0MOB/HFxngmrOMxuX8y4y+vipe0bVjbTxRymWQhX8KtIbv/WyIYtd+GvPtPRPprCe9//Rd44K1wVUW57Lu406Mq/QxNuAycjfHjLBcUSa1jH2Tls9r81NqNo2GHNpeccYA685smg+llf39a4jJrpGI/s2bLLt7/7e9M4+Nlj6DxjVuU608A1oy/o7qGifY0cG7VMjRnIt7uI+3ij50lZPAfsjLxlk1VEBzyV5e3VK8sQLL8tLIA0DuAZXk9Ud0WiuWRZMXkAksTTCNz77F+kJ7G3zk+h/g7m2vCNeSddQAbfC62BoGpbzESJ0twwlJbcBzAjIWOWIyC6VelO0SlE7jxnE6AksAZos8Z7O2hj2sgRTXZJovymzKuWi5NxlHFnjP4iBLnU7Kvl2H/+Xer6NFbD0W1lEjLnjdCBJfYYSkdtz5V9xDybshHsv3D+WhCX+xQ0dvQR8KFcVUUUByaXWoXy5Q5EcIKGQHn4ygidu/ePTYxxzL/KtofyQey6RubSq84xp5Ms6V6IpY0c/mNQT0tQ2tV2ywWRxXbeAj+94o/379ic46/J/DgpB9nLeKbKX8wZfAJJ821yeZcCKNkiq5QG4qgH+lKbQ0vR6AQ+LABWOLYuEwP8NXIi6ty1TC/NbYPVipqYMCn4tVsfhpUJvgcgsp8fBxUJtS2TfzPbtbG7Pbt2+zdu3f+F7Npq3I0HfSSfX7/OP942oVULhTb0Aidruytc8gJo6nrEvX5Q2ByPLoTdI1MuoSflkLFqXEGtg2fM8dbRJIevz9/YuRAgpZuAUovCdEw4xjQ54UWRNLatQiBcatDwtfQgsqTlVFzRa6n9v2oCqt/00sVkwv91bwQRdVcnTerdSFKZVseEM91B8TFTsTflVI1Dxq+4WnNe4gRSVnFNmr3W1xV2GAvJnx89B40zdMWwFX66RgaIDFnYefIFdiPxIsOFZJkTNEHEw7h14nzSjevhp/uVwkNaeT2c0/fecxpfqCe/GCT5EhJ8ecsGNaUjWbbFxVjzlFr2ujftHG/10UQAz+1AASph5N1rEEHMyPm2DD8zXR8NkNIuzq6tNQbitRGA32/6K2qNtyOVL87AaofUgTJTBVttbG8q4FTHVP2dlT4dhb6bqiEcUqddXsQo+l0Sts/SM+wQ8UjwfdhwuW+ruBw09gLPL/X+sFO6uDLCm14KahwiI0oO5WH/TtqRrvp2pJHX/sz98vgT7Ppl8H98b6mHLHPD/4f7ZvOp9fta8vIi2r7XVmvlQbKdf1RpaRqcB0bvhSh3rUTpRlYxgp9dX2DcCrZY3QAJ18maH60yvh/vPi0t64IQEvVH3tzoO53lFx6saNZXSgllVaZYhG8GVjSxWWHo9VCRVlpsibka8QzTSXe27VYi2TAsOX0oojXW77a8gIjaOfQmCpOkM2zZMclcgeXzIS/XVcq2ncFRm57eTJvnOBe+HDt6dZQeikkYZSKBjmOniHxZB4tPPOmyA7MtcIOILaFpfbOkEw8AH9zpV9K9e8OvbrRxleCOooAAHcXZ+tyiZv1YOE+CfaO2JBFktcbYAcvNjyRipdip6zzursTDKy35ua274EHkhS3fQsk8pXiBVwJLIpTS+9JbBscErrpSmhERfk1tZUohNRedq3GawSNjs5uTGW6UOx1W4odp9j0RsUWA/dGoO/dnXgP9rcILwjfA6kaIungPckephV3KA7sIvJYu5eeU5wVELdfl9rtItrsT4qZKLEQfYrfxCO0OjbE3gjU7NV2yGuI13vek7uAgOHE6Q1TunQ7poT5kGydWt0KCvnT0nXe3SiOknIQW9y+4OqeTzLU6ZrOZxd2L1psruE+F3lFhcCwdTE0hVAHYHh6XwYA7MbUcR5KHX5ylpLrW3MJrXs6a6SGkau3LddLvW3dfJ0+A3L7sTMg6a9Z+prEO9amdk3iFVHzRup519T7DBhTacKt9vL5OMohWgCtmEO3M6pSuQr/LMAY0spbiVhSIpu3fIjf7kqIDm/w5jmY8v5wOnYv9eJ6vcgzmVJBwloymzmm6LFJYPuki/Fu7M+nYjKefDEJOEbBeOLjY0f+FDOTdjSeTRdx0I4mGI31yOhbrvP8oQYvR0Lh0yhOkbm6CXMH+4fej36tHuiezrfv1W/9Fw=="
shrincs_block publishB := symRun {} publishCode 0x1000#64 5
proof_archive 23419 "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"
end RowsLoop
section Traversal
variable {w : BitVec 32} {a b : Top.Child} {pairs : List (Nat × Nat)}
  {base sp : Word} {v : MachineState}
def checkpoint (i : Nat) := 0xf70000+8*i
shrincs_block downFirst := symRun {} (downCode.take 1) 4096#64 1
shrincs_block downTest := symRun {} ((downCode.drop 1).take 3) 4096#64 3
shrincs_block downPtrs := symRun {} ((downCode.drop 4).take 2) 4096#64 2
shrincs_block downRead := symRun {} ((downCode.drop 6).take 6) 4096#64 6
shrincs_block downSave := symRun {} (downCode.drop 12) 4096#64 3
proof_archive 4974 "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"
shrincs_block upRootTest := symRun {} (upCode.take 2) 4096#64 2
shrincs_block upParity := symRun {} ((upCode.drop 2).take 2) 4096#64 2
shrincs_block upSibling := symRun {} ((upCode.drop 21).take 2) 4096#64 2
shrincs_block upRoot := symRun {} (upCode.drop 23) 4096#64 3
proof_archive 2861 "vZbBbtNAEIbvfYqREJVNTGQ72+C2BAScQahB9FBFluOsk6WJ7Xo3prkhIVXlxoF7uQFPwJ1HyZMwu3YS242TVILGrZLdGc9m//m/jcWIRgmdwDR2BeUCtJEPR/AqGtAXAtgEYh9DcqhjKMYQb+JUB+f1PcCXxgZqckjFCR1C89LB4Ckwmc4wwuApODbR4Uilz68/gzCgK2jMZXkONl4C53+AyCprLMC7OtACMaIhLtQ4tIGOOZUfHV2mqlKAN1RXzessp22c5sWhjM+vP0FsZGmvcevxIikbHHWgP8MVRl5KYczC86oeWiZIU3jnFGw9uwE4m8QeTDkLh3l6k0/7gHKauEMNMwbUZ6gjlk5owEIK85ufrsFnk5Np6CZ0HEmpT6JIvJONSIJxtjoH1F0kLGXe2HjuGmxgYMwIpiG40HkmE+c3v2TVj3DWnU26whP45SL17sZ+D0P+yAuHVElbbhXK/KBNMqWJ5ThyoLQmlklwoEMDtNh/TMzDthp2wF1oQy9QGW1dPZkmkinu8Opb3suFqqCEgjPcxakxv/oKL5l4T338vm884bLwQ+8Yogkdent5ZhSOZ3BGL+Q2eDxmAt///AZ66fkC+mkmHG7TlK05tDdFnT1RdrvLsSH/0vLYVGn5+Zfv0NqZAILXbQIeSu+aSwYcsmTAat8fBFFfeCyUTk2NZBoacWqw1OCpMUnRdDJtcXCgiCgWSjNiuRdZ4Ia4Ykh74AmI04rxsVxTJF7I0UNlBt56CRMzRYBWRskuo6RDinUXcOiGkkQisvqKO3OhpUUh9/f3wcqcjF0oIPLErkGk4WyAZEvxMi9551fEKDHTXoGeGnTuxkwUBIoKtStAg6Hg2xJNAlZbJS5Q4qyPx9TQxXbeIknKYhPp/RqgsugmqjT7EdOLKBHLrkepjVcJJVyCVHlYFW5YNSTdCzLZ6bPkRvpanXx64eMKpTjihfm7ItXNurSWKWs3qPCvABW6pIYrI7elNxi4Hue4PHZC9hnczMLr3WUfmA5YB/hbXzBizmeJnoZiJ2dsCcfxqmwUSB5w+cw8YC29muCP6/8yaqvelQd4VV3ptNf60qpOWnLWvCQmvu7Fq+7m073yILPyJvbsrqaUzzprHdnCB4YdHCkfg+T/9rN+iyfrHIlHnU0IAdks6cm/"
shrincs_block upParent := symRun {} ((upCode.drop 4).take 4) 4096#64 4
shrincs_block upPtrs := symRun {} ((upCode.drop 8).take 2) 4096#64 2
shrincs_block upRead := symRun {} ((upCode.drop 10).take 3) 4096#64 3
shrincs_block upFive := symRun {} ((upCode.drop 13).take 2) 4096#64 2
shrincs_block upSum := symRun {} ((upCode.drop 15).take 4) 4096#64 4
shrincs_block upRestore := symRun {} ((upCode.drop 19).take 2) 4096#64 2
proof_archive 5105 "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"
shrincs_block tipJump := symRun {} [0x61c0006f#32] 4096#64 1
proof_archive 3458 "rVbNbttGEL77KQbohbQJgqIdRbaiBEZvBVoEMdAcAoNYkktxpRXJkEtKMnwoUKBwrn2B9FCg6RP03kfRk3R2+CtZdlu0kmFod2dnZr/55ttVMU9zvgIlMk9yVnEw4gCu4Os05NcKxAqyAIxFKhIe6jlwNuNR4DjOOIK1aZ4Afow4wx2FjZYzND97eemaYIiQJudcveNzsDcTXHwPQq9IXLkYubD79CtNxAInBLyCiXthwhU53T38CMqCG8WzQqdRwDl+Fc7/BqoL5Z6PL5qpw0B6mjzBcNHFxWI41Jt3Dz9AZtVm3yIYWWtUD65m4G/RVeorJhLYff5SWXmZWFllzStrVe0+/65tgljI0MvTUiGIIgn5hoeeFMmyxa8exIFpj/APEDXEKBboOV/DBxF5CeZk+FtIV3zOzFtgCrIKl2NdF9o8LIyB5584jgkf+pp8de7e6lxqK7sofYwHruPAiDwHMUvmHDyC/sXlaAohD0TIdSH5hgVKn87Tp7NVzpICjGK7elcmXs5lGmiWfFOuMsgjWedTYYKgclEJJk3Lr2o7L40izRvMDl6Mxw5QmXCTVfNlXmEGOp0muNkEEyECSlUZLNYAn4Q8gkKmClPSbPmOKVMf1BARMUfTScU8ARe4LDiMzNPw3A5YxgKhtiBOVEN07cPzeYSDhok9D6VqeLhoSbnYJyW65InK0R+cgXtxWickyEG3tugIQ3Wr0A2uqTSzv2dSd8UMbrgqMzuTLPEqmjsHp7UvkPH1lqOhZv2KIc5GZhesZlEhmY882iBD5IBLFm2/nUKRSaHg1fR1vdBwT8e81b8DVvAC+EcvzT2psI4oCsiBOF0DBqNzLiDK0xVIxH8tVAz8Psadf/5BjvhtRyQDS2RL7rEQm0LMYwW23RbaeM/k8i0e36Z8m3JUg4Qhxs4wu6r5ZbDk/7JuSIlB3WoPhOZEU2OVhqUsB8VrDP6P6hnLlqHGss90qYcxDpeI5F56wwSXhwkuDxI0lvtVp7Ax9UJlu2g+AHHQ8ss65LRZMm1XfzveDNSn27D79AtuGU2HehTTjrrC+jfqXBkokSawsJATUBYimUNT+n5RMwWt78FHgsHsdeOB0BKaqiSD91CUQYCRkXQi7s0MHPSn6kj0LMPI9R4YyCfzpFA5plQiiW4ylgy1BN7maQbrmOccU5HI+I5iurjov7+kyACHzualoz/7AqDtC3HHa+r0GkRWTR/rNknCa7XX6WcHkuJsLicchR2Nw0JRvNDv4gUsCUXIFDas0fvQSi4ZWT9hcDY5fZyWs4noJLi74dlVp6u7n37uUjkgI92yw/HZkebCrFnoMqfXYIQeteVRHx+8A+oSif/WkM/VqWmaUUtB3RSjrpP/poJ1WlAmUSrDevKYvJKvPEXFPKz0sSI0IF/N6ouyk0na5pGbqs2ViO7xj83xERHPT8skLPozBPQu6WjgIfABQaI9ab3nET5M9J0vpBULS6aWPrb1xrMCjQX9d62oTIDa8Y2nr2JSe3/r1ZdF3DOFksY1is107L3blqSV7qy9u2nws1FD2u8PAaOr7hC0+v47Btwz4B1XR0GSjLSb7ovMk/DqT1tiOnMhVhmDNJFbfQkjGaxGUmMrTbi3KuVtI44N9i1Ovkaly7W56NpkiWXC3JOxgQJj4R5nZ+OTbdWkj0LqYxl9223fUOk6oSfUXf+IQocol0iQ6zDMiZsE6h319h3iMly8wAfn7uGL3jNopH37o4rWbetkZV85Hvt4QlM6R0/o24Gjf6iCrdc70C95HiwzfLNj8PrhGbOch9c5Z2DcDV+fzmbUykofUU+Oa5i0RdRLz9AmGuPz2DFP/gI="
variable {z : Nat}
proof_archive 35695 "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"
end Traversal

def buildGateCodeK : List (BitVec 32) := [0x05458463#32]
def buildAdvanceCodeK : List (BitVec 32) := [0x00258593#32, 0xfbdff06f#32]
shrincs_block buildGateBlockK := symRun {} buildGateCodeK 0x1000#64 1
shrincs_block buildAdvanceBlockK := symRun {} buildAdvanceCodeK 0x1000#64 2
shrincs_block skipExitK := symRun {} [0x0700006f#32] 0x1000#64 1
shrincs_block leaveRowsK := symRun {} [0x1cc0006f#32] 0x1000#64 1
def rowsSetupK : List (BitVec 32) := rowsSetup.take 18 ++ [0x110f8f13#32,0x0f0f8f93#32]
shrincs_block rowTargetsK := symRun {} (rowsSetupK.drop 18) 0x1000#64 2

-- Yukon F1 (signer fallback cut 1; ours): the K schedule proofs restored from U2 (our K5b/K6R/K13R keygen schedule, written for the native keygen and removed with it by KGP); the signer fallback runs a copy of `scheduleK` (`signer_runs`).
-- Inlined K13R/XO helpers for F1 scheduleK (avoids modifying SrRead/SrTopBlk/S54KgMerged)
def indexCodeK : List (BitVec 32) := [
  0x0044e303#32, 0x0304b383#32, 0x0266f6b3#32, 0x02677733#32, 0x02770733#32,
  0x00d70733#32, 0x02677733#32, 0x00c4e303#32, 0x00371713#32, 0x00e30333#32,
  0x00289393#32, 0x00730e33#32, 0x004e4313#32]
shrincs_block indexBlockK := symRun {} indexCodeK 0x1000#64 13

/-- Yukon XO: flipping bit 2 of an 8-aligned base plus `c < 8` is adding `c ^^^ 4`. -/
theorem xor4_splitK (k c : Nat) (hc : c < 2^3) : (2^3*k + c) ^^^ 4 = 2^3*k + (c ^^^ 4) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h4 : c ^^^ 4 < 2^3 := Nat.xor_lt_two_pow hc (by decide)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add k hc, Nat.testBit_two_pow_mul_add k h4, Nat.testBit_xor]
  split
  · rfl
  · have : Nat.testBit 4 j = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 4 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- Yukon XO: the other side's Packed.slot is this side's Packed.slot with bit 2 flipped (`xori x6,x28,4`). -/
theorem slot_xor4K {b x side : Nat} (ba : b % 8 = 0) (hb : b < 2^32) (hx : x < 2^20) (hs : side < 2) :
    BitVec.ofNat 64 (Packed.slot b x side) ^^^ 4#64 = BitVec.ofNat 64 (Packed.slot b x (1-side)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : Packed.slot b x side < 2^64 := by unfold Packed.slot; omega
  have h2 : Packed.slot b x (1-side) < 2^64 := by unfold Packed.slot; omega
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt h1, bv_ofNat_toNat_of_lt h2]
  show Packed.slot b x side ^^^ 4 = Packed.slot b x (1-side)
  unfold Packed.slot
  obtain ⟨q, hq⟩ : ∃ q, b + 8*x = 2^3*q := ⟨(b+8*x)/8, by omega⟩
  rw [hq, show 2^3*q + 4*(1-side) = 2^3*q + (4*side ^^^ 4) by interval_cases side <;> rfl]
  exact xor4_splitK q (4*side) (by omega)

theorem index_runK (hc : CodeAt im pc indexCodeK) (s : MachineState) (hp : s.pc = pc)
    (a m b side : Nat) (hm : 0 < m) (hu : m ≤ 2^20) (hs : side < 2) (ba : b % 8 = 0)
    (row : Packed.RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (v : Node) (hv : InMerkle v ∨ m = 1)
    (lo : s.getReg .x13 = nodeLo0 v) (hi : s.getReg .x14 = nodeLo1 v) :
    ∃ t, Steps im s 13 25 t ∧ t.pc = pc + 52 ∧
      t.getReg .x6 = BitVec.ofNat 64 (Packed.slot b (v.toNat % m) (1-side)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (Packed.slot b (v.toNat % m) side) ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have ha := row.align
  have hb := row.bound
  have hm' : MEMORY_BYTES = 2^24 := rfl
  let d := (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64
  let k := s.getMem (s.getReg .x9 + 48#64)
  have hd : d.toNat = m := by
    simp [d,base,row.modulus]; omega
  have hk : k.toNat = 2^64 % m := by
    unfold k
    rw [base, bv_ofNat_add a 48, row.radix]
  have bb : (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 =
      BitVec.ofNat 64 b := by
    rw [base, bv_ofNat_add a 8, ← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have red : rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d =
      BitVec.ofNat 64 (v.toNat % m) := by
    rw [lo, hi]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by have := Nat.mod_lt v.toNat hm; omega)]
    exact (residue_eq v d k (by omega) (by omega) (by rw [hd]; exact hk) (by rw [hd]; exact hv)).trans (by rw [hd])
  have offset : BitVec.ofNat 64 b + (BitVec.ofNat 64 (v.toNat % m) <<< 3) =
      BitVec.ofNat 64 (b + 8*(v.toNat % m)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h28 : (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2) = BitVec.ofNat 64 (Packed.slot b (v.toNat % m) side) := by
    rw [bb, red, offset, par]
    interval_cases side <;> exact bv_ofNat_add _ _
  have hb32 : b < 2^32 := by
    rw [← row.buckets]
    exact BitVec.isLt _
  refine ⟨_,symRun_reloc indexBlockK (by decide) hc s hp ?_,bv_reloc_pc0 pc 52,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,indexBlockK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  · change ((extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2)) ^^^ 4#64 = _
    rw [h28]
    exact slot_xor4K ba hb32 (by have := Nat.mod_lt v.toNat hm; omega) hs
  · change (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2) = _
    exact h28


/-- K13R (keygen only; idea: RKursatV, submission 0ba8e4cd, #13): the lookup without its reduction, which ran in
the keygen's shared left-entry body: x6 already holds the right-bucket head Packed.slot. -/
private theorem batchUseAt_dispatchK {entry : Word} {dst eb x q : Nat} {out Y : List Nat}
    {s t : MachineState} (h : BatchUseAt entry dst eb x q out Y s) (g : RegsPreserved [.x1] s t)
    (mem : ∀ p, t.getMem p = s.getMem p) : BatchUseAt entry dst eb x q out Y t := by
  refine ⟨?_,(g _ (by decide)).trans h.left,(g _ (by decide)).trans h.right,
    (g _ (by decide)).trans h.slab,(g _ (by decide)).trans h.count,
    (g _ (by decide)).trans h.cursor,?_,fun i hi => (mem _).trans (h.array i hi)⟩
  · rw [g _ (by decide),h.target]
  · exact Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) h.chain

proof_archive 12003 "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"
section F1RowsK
set_option maxRecDepth 16000
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt}
variable {y : Nat} {U J : List Nat} {remaining : Nat}
variable {pq : Word}
variable {image : Image}

theorem bvK1 {a b c : Word} (base : Word) (h : a + b = c) : base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

theorem even_offK {code : List (BitVec 32)} (hc : CodeAt im pc code) (c : Nat) (h : c % 4 = 0)
    (_lt : c < 2^32) : (pc + BitVec.ofNat 64 c) &&& ~~~1#64 = pc + BitVec.ofNat 64 c := by
  apply bv_and_not_one_of_even
  have := hc.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem batch_alignedK (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    alignToDword (BitVec.ofNat 64 (a+d)) = BitVec.ofNat 64 a ∧
      byteOffset (BitVec.ofNat 64 (a+d)) = d := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have h₀ := bv_ofNat_toNat_of_lt (show a < 2^64 by omega)
  have h₁ := bv_ofNat_toNat_of_lt (show a+d < 2^64 by omega)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, h₀, h₁]
    omega
  · rw [byteOffset_eq,h₁]
    omega

theorem batch_halfK (s : MachineState) (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    (s.getHalfword (BitVec.ofNat 64 (a+d))).toNat =
      (s.getMem (BitVec.ofNat 64 a)).toNat / 2^(16*(d/2)) % 65536 := by
  obtain ⟨al,off⟩ := batch_alignedK a d ha hd hb
  rw [MachineState.getHalfword, al, off]
  simp [extractHalfword, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem batch_upperK (w : Word) (v : BitVec 32) :
    (replaceWord32 w 1 v).toNat = w.toNat % 2^32 + 2^32 * v.toNat := by
  have h : w &&& 4294967295#64 = BitVec.ofNat 64 (w.toNat % 2^32) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (4294967295#64 : Word) = BitVec.ofNat 64 (2^32-1) by rfl,
      BitVec.toNat_and, bv_ofNat_toNat_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (by omega)]
  change (w &&& 4294967295#64 ||| v.zeroExtend 64 <<< 32).toNat = _
  rw [h, show v.zeroExtend 64 = BitVec.ofNat 64 v.toNat by
    apply BitVec.eq_of_toNat_eq; simp,
    two_halves (Nat.mod_lt _ (by decide)) v.isLt,
    bv_ofNat_toNat_of_lt (by have := v.isLt; omega)]

def prependLinkCodeK : List (BitVec 32) :=
  [0x004e6303#32, 0x03031393#32, 0x0303d393#32, 0x0077aa23#32]

def prependSlotCodeK : List (BitVec 32) :=
  [0x01035313#32, 0x0013be93#32, 0x40660f33#32, 0x03df0f33#32,
    0x01e30333#32, 0x01031313#32, 0x00c36333#32, 0x006e2223#32]


set_option maxHeartbeats 800000 in
proof_archive 2448 "rVbNbttGEL7nKQYoDEjIlo1kWTEc2UFUqBfbcSC1CQLDIVbkSGSz5DLctX56KpBL+hS5FGj7BLnnUfQkmVn+2LJYGC4qCVjuzHyz87cfZSPUOSaQ5ZhhGvoqTt+fQisK4Ah+1CG+sBAnco6QBZXNGZmw6rT9COjTMmR6LoMoTnFipcU2wTOSGY8wxwQkgQQkyUtpS4yUtJV7h6R/QmrkLdZbOWXt40PY/PEnnI/OL8Zv/eHbn0cTNmUdNunKaJS2Y5y78+foHr1Vlz0PY/saA0/PKAzo90CWCExtvt6BdA4aIC38vtNvcxSKrDt9FwQlfOQ8KbSwhKNjCoL9nFNZW7uHtj2refMDdN/tdx1w8+kjWAETi5kpy22gR19Lqr/AVoV8zCeSgCI0r3I0mC8whEtv1Rfe6ukVgRzA+QSC1cn0G3JZlr5ro6dNCS9hD/oHB/v99i3Pm0+/QyYKLGeZETKeueWuAwQbYVriAGiClAzwjc7D/e6tOmVt6NwpFutvTm8DKoNwA+A6T9fkODRxkoFOFW8iuUCIEp7IW6NBcXXfdXsMyWeqMlu6oaOGclmPeUDZI+gE55JszH/rZhEBAQk8cMLSr1Pc7y42Z/ZZHYQDLchZC1c2l4HdqVyTE+i0vd8w16OVpfvKwqb2VwUEkFmm1pUFfvD1zHdZ+fjB6V2FL7ciEKT2TBTP7DieR2zph/HCz/TyykGCSKY0xtxAVwNeXBzL8tFZ5Uu4ZEeJDv3iXGWpeFd1HTnz3cgHgwH0DttwcnJC6z1j+9A0S32hcRme4YxuZ50wbwlyS9JcgqqHOc6IGmHz+W9fmHUyvk79HJXe4tMh7d/zcAIxrwHiz+e+mC4KQz8LnjD/dvrCOZ6sE0e0Xr7FA4w24Ivn5W/z+R8y//oF6gsCl2M018p6eqriuRF3AyCHRlywzpNKlU+RVqERL8Iw93AhlRgVS3mlS7oVFYkKGQRozGup4lDkPAPF41Br5cnUtdnm1yhCDOIQqy3Xs/S4VX/XUbEtk2G4XeDtFOvqWO1WvyC45mRJ8VOskC/TncR+SS+yQnCmZXgap6E3y3XC0y+qpBdX//vpw7g+96GBAOCK7idERVAxdUTDrzeT/e8BEo80B5hgMuKTd7r/sDAnlv5jOFGC+RzFztDQpLtOc2/FUlb5FBzAJNDMAa1W7/C7fq/iYLryvYIUGhXH9Vtoly72bsgiqpkpioowTKZiC4NnJ3SVU5mgH0PJGNz766mxZZmJ9nQ6z6FT7u4jnKIxlSd+NT36Bg=="
set_option maxHeartbeats 800000 in
theorem prepend_slotK (hc : CodeAt image pc prependSlotCodeK)
    (s : MachineState) (hp : s.pc = pc) (a w j : Nat)
    (aa : a%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (hw : w < 2^32) (hj : j+1 < 65536)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 a)
    (slotReg : s.getReg .x6 = BitVec.ofNat 64 w) (headReg : s.getReg .x7 = BitVec.ofNat 64 (w % 65536))
    (index : s.getReg .x12 = BitVec.ofNat 64 (j+1)) :
    let z := j+1 + 65536*(if w % 65536 = 0 then j+1 else w/65536)
    ∃ t, Steps image s 8 11 t ∧ t.pc = pc+32 ∧ RegsPreserved [.x6,.x29,.x30] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 a then
        replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 z) else s.getMem p := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  let old := BitVec.ofNat 64 (w/65536)
  let new := BitVec.ofNat 64 (j+1)
  have sh : BitVec.ofNat 64 w >>> 16 = old := by
    apply BitVec.eq_of_toNat_eq
    simp [old, Nat.shiftRight_eq_div_pow]
    omega
  have eq : BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 = true ↔ w % 65536 = 0 := by
    simp [BitVec.ult,bv_ofNat_toNat_of_lt (by omega : w % 65536 < 2^64)]
  have select : old + (new - old) * (if BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 then 1 else 0) =
      BitVec.ofNat 64 (if w % 65536 = 0 then j+1 else w/65536) := by
    by_cases h : w % 65536 = 0
    · rw [if_pos (eq.mpr h),if_pos h]
      change old + (new - old) * 1#64 = new
      rw [BitVec.mul_one,BitVec.add_comm,BitVec.sub_add_cancel]
    · rw [if_neg (eq.not.mpr h),if_neg h]
      change old + (new - old) * 0#64 = old
      rw [BitVec.mul_zero,BitVec.add_zero]
  set tail := if w % 65536 = 0 then j+1 else w/65536
  have ht : tail < 65536 := by unfold tail; split <;> omega
  have pack : (BitVec.ofNat 64 tail <<< 16) ||| new = BitVec.ofNat 64 (j+1 + 65536*tail) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, new,
      bv_ofNat_toNat_of_lt (show tail < 2^64 by omega), bv_ofNat_toNat_of_lt (show j+1 < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show j+1+65536*tail < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm tail,
      ← Nat.two_pow_add_eq_or_of_lt (show j+1 < 2^16 by omega), Nat.add_comm]
  refine ⟨_,symRun_reloc prependSlotBlock rfl hc s hp ?_,bv_reloc_pc0 pc 32,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,prependSlotBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      ptr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · intro q
    simp only [SymState.toState_getMem,prependSlotBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      StoreKind.merge,BitVec.add_zero,ptr,slotReg,headReg,index]
    have sh' : BitVec.ofNat 64 w >>> ((16#64).toNat % 64) = old := sh
    rw [sh']
    change (if q = BitVec.ofNat 64 a then replaceWord32 (s.getMem (BitVec.ofNat 64 a)) 1
      (((old + (new-old) * (if BitVec.ult (BitVec.ofNat 64 (w%65536)) 1#64 then 1 else 0)) <<< 16 ||| new).truncate 32)
      else s.getMem q) = _
    rw [select,pack]
    split <;> rename_i h
    · subst q
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl


theorem left_entry_addressK (s : MachineState)
    {eb x : Nat} (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) =
      BitVec.ofNat 64 (eb + 24*x) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr : s.getReg .x10 + ((((s.getReg .x12 + (-1 : Word)) <<< 1) +
      (s.getReg .x12 + (-1 : Word))) <<< 3) = BitVec.ofNat 64 (eb + 24*x) := by
    rw [base, idx, ← bv_ofNat_add x 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1 : Word) = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64))]
  exact addr

theorem root_loadK (hc : CodeAt image pc batchLeftLoadCode) (s : MachineState) (hp : s.pc = pc)
    {eb x : Nat} (ha : eb % 8 = 0) (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    let a := BitVec.ofNat 64 (eb + 24*x)
    ∃ t, Steps image s 7 7 t ∧ t.pc = pc + 28 ∧ t.getReg .x15 = a ∧
      t.getReg .x13 = s.getMem a ∧ t.getReg .x14 = s.getMem (a + 8) ∧
      RegsPreserved [.x13,.x14,.x15,.x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr' := left_entry_addressK s hb base idx
  have run := symRun_reloc rootLoadBlock rfl hc s hp (by
    simp only [Result.obligs, rootLoadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [addr']
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := rootLoadBlock.res.st.toState s (rootLoadBlock.res.pc.eval s + (pc-4096#64))
  refine ⟨t,run,bv_reloc_pc0 pc 28,?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals
    simp only [t, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]
    rw [addr'] <;> rfl


/-- K13R: one left-entry load/reduce body (`batchLeftPrepareCode ++ indexCodeK ++ jalr x0,0(x1)`), shared by the
bucket build and the rows (idea: RKursatV, submission 0ba8e4cd, #13). -/
def leftBodyK := batchLeftPrepareCode ++ indexCodeK ++ [0x00008067#32]

proof_archive 4388 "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"
set_option maxHeartbeats 800000 in
proof_archive 11653 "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"
set_option maxHeartbeats 800000 in
theorem batch_build_runK (hc : CodeAt image pc batchBuildCodeK) (hb : CodeAt image (pc+1012) leftBodyK) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (room : eb+24*r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a+56 ≤ eb)
    (todo done : List Nat) (distinct : (todo.reverse ++ done).Nodup)
    (valid : ∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m=1))
    (old : ∀ j ∈ done, j < r.es.length)
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start%2 = 0) (sz : start+2*todo.length = stop)
    (bound : stop ≤ MEMORY_BYTES) (sep : stop ≤ eb ∨ b+8*m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < todo.length,
      (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat = todo.getD j 0+1)
    (row : Packed.RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (ents : EntsAt s eb r.es) (buckets : BatchBuckets s b m eb r done) :
    ∃ t, Steps image s (40*todo.length+1) (55*todo.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s t ∧ Payload s t eb r.es.length ∧
      t.getReg .x11 = BitVec.ofNat 64 stop ∧ BatchBuckets t b m eb r (todo.reverse ++ done) := by
  have cg : CodeAt image pc buildGateCodeK := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cl : CodeAt image (pc+4) [0x0005d603#32] := CodeAt.sub hc 1 1 (by decide)
  have cp : CodeAt image (pc+8) batchPrependCodeK := CodeAt.sub hc 2 14 (by decide)
  have cb : CodeAt image (pc+8+1004) leftBodyK := by rw [bvK1 pc (show (8:Word)+1004 = 1012 from rfl)]; exact hb
  have ca : CodeAt image (pc+64) buildAdvanceCodeK := CodeAt.sub hc 16 2 (by decide)
  have hmem : MEMORY_BYTES = 2^24 := rfl
  induction todo generalizing s done start with
  | nil =>
    obtain ⟨t,run,pt,g,mem⟩ := build_gateK cg s hp
    have eq : start = stop := by simpa using sz
    rw [scan,last,eq,if_pos rfl] at pt
    have keepBuckets : BatchBuckets t b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    exact ⟨t,run,pt,g.mono (by decide),fun q _ => mem q,payload_of_mem (fun _ _ _ => mem _),
      (g _ (by decide)).trans (scan.trans (congrArg (BitVec.ofNat 64) eq)),keepBuckets⟩
  | cons j todo ih =>
    have len : start+2*(todo.length+1) = stop := sz
    have h₀ := valid j (by simp)
    have distinct' : (todo.reverse ++ j::done).Nodup := by simpa using distinct
    have fresh : j ∉ done := (List.nodup_cons.mp (List.nodup_append.mp distinct').2.1).1
    obtain ⟨u,gate,pu,gu,mu⟩ := build_gateK cg s hp
    rw [if_neg (by rw [scan,last,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega)] at pu
    have jIdx : (u.getHalfword (BitVec.ofNat 64 start)).toNat = j+1 := by
      simpa only [MachineState.getHalfword,mu,Nat.mul_zero,Nat.add_zero,List.getD_cons_zero] using indices 0 (by simp)
    obtain ⟨v,read,pv,idx,gv,mv⟩ :=
      build_loadK cl u pu start j al (by omega) ((gu _ (by decide)).trans scan) jIdx
    have gr : RegsPreserved [.x12] s v := gu.trans gv (by decide) (by decide)
    have mem (q : Word) : v.getMem q = s.getMem q := (mv q).trans (mu q)
    have rowv : Packed.RowAt v a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mem]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have entv : EntsAt v eb r.es := by
      intro k hk
      simpa only [EntAt,Val,lw,mem] using ents k hk
    have bv : BatchBuckets v b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    rw [BitVec.add_assoc] at pv
    obtain ⟨w,put,pw,gw,frame,payload,_,bw⟩ := batch_prepend_runK cp cb v pv hm hu ba be ea r done j
      room h₀.1 (by omega) old fresh rowv ((gr _ (by decide)).trans base)
      ((gr _ (by decide)).trans slab) ((gr _ (by decide)).trans side) idx entv h₀.2 bv
    rw [BitVec.add_assoc] at pw
    obtain ⟨x,advance,px,x11,gx,mx⟩ := build_advanceK ca w pw start
      ((gw _ (by decide)).trans ((gr _ (by decide)).trans scan))
    have gp : RegsPreserved [.x1,.x4,.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s w :=
      gr.trans gw (by decide) (by decide)
    have g : RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s x :=
      gp.trans gx (by decide) (by decide)
    have fr : MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s x := by
      intro q hq
      have lo := hq (eb,eb+24*r.es.length) (by simp)
      have hi := hq (b,b+8*m) (by simp)
      change q.toNat < eb ∨ eb+24*r.es.length ≤ q.toNat at lo
      change q.toNat < b ∨ b+8*m ≤ q.toNat at hi
      have hz := Nat.mod_lt (r.at' j).toNat hm
      rw [mx,frame,mem]
      intro rng hrng
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · change q.toNat < eb+24*j+16 ∨ eb+24*(j+1) ≤ q.toNat
        omega
      · change q.toNat < b+8*((r.at' j).toNat % m) ∨ b+8*((r.at' j).toNat % m+1) ≤ q.toNat
        omega
    have entry : Payload s x eb r.es.length := (payload_of_mem (fun _ _ _ => mem _)).trans
      (payload.trans (payload_of_mem (fun _ _ _ => mx _)))
    have entx : EntsAt x eb r.es := by
      intro k hk
      obtain ⟨e0,e1,e2,_⟩ := entry k hk
      simpa only [EntAt,Val,e0,e1,e2] using ents k hk
    have bx : BatchBuckets x b m eb r (j::done) := by
      intro k hk
      obtain ⟨h,q,l⟩ := bw k hk
      exact ⟨by simpa only [MachineState.getHalfword,mx] using h,
        by simpa only [MachineState.getHalfword,mx] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mx]) l⟩
    have before (d : Nat) (hd : d < eb) : x.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
      apply fr
      intro rng hrng
      have ha := bv_ofNat_toNat_of_lt (show d < 2^64 by omega)
      rw [ha]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · exact Or.inl hd
      · exact Or.inl (by omega : d < b)
    have rowx : Packed.RowAt x a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [before _ (by omega)]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have nextIndices (k : Nat) (hk : k < todo.length) :
        (x.getHalfword (BitVec.ofNat 64 (start+2+2*k))).toNat = todo.getD k 0+1 := by
      have eq : start+2+2*k = start+2*(k+1) := by omega
      have at_ : (BitVec.ofNat 64 (start+2+2*k)).toNat = start+2+2*k :=
        bv_ofNat_toNat_of_lt (by omega)
      have hh := indices (k+1) (by simp; omega)
      rw [MachineState.getHalfword, fr]
      · rw [eq]
        exact hh
      · intro rng hrng
        rw [alignToDword_toNat,at_]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
        rcases hrng with rfl | rfl
        · change _ < eb ∨ eb+24*r.es.length ≤ _
          omega
        · change _ < b ∨ b+8*m ≤ _
          omega
    obtain ⟨out,rest,pout,keep,mout,data,lastOut,qs⟩ :=
      ih (j::done) distinct' (fun k hk => valid k (by simp [hk]))
        (fun k hk => by
          rcases List.mem_cons.mp hk with rfl | h
          · exact h₀.1
          · exact old k h)
        x px (start+2) (by omega) (by omega) (by omega) x11 ((g _ (by decide)).trans last)
        nextIndices rowx ((g _ (by decide)).trans base) ((g _ (by decide)).trans slab)
        ((g _ (by decide)).trans side) entx bx
    have run := ((((gate.trans read).trans put).trans advance).trans rest)
    rw [List.length_cons]
    refine ⟨out,?_,pout,g.trans keep (by decide) (by decide),fr.trans mout,entry.trans data,lastOut,?_⟩
    · convert run using 1 <;> omega
    · simpa using qs

def rowBodyK := rowArgs ++ batchRowMarkCode ++ [0x00008067#32]

def rowTempK := Reg.x1 :: rowTemp

theorem RowLive.moveK (h : RowLive orig pc i cap F b s remaining es J)
    (d : RowInputs orig i m cap k x n F a b) {rs : List Reg}
    (g : RegsPreserved rs s t) (sub : rs ⊆ rowTempK)
    (mem : MemEqOutside (markArea b.1.es.length) s t) :
    RowLive orig pc i cap F b t remaining es J := by
  have keep : RegsPreserved rowTempK s t := fun r hr => g _ (fun h => hr (sub h))
  have := h.room
  have := h.size
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨h.here.keep keep (by decide),(keep _ (by decide)).trans h.stack,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,
    (keep _ (by decide)).trans h.side,(keep _ (by decide)).trans h.radix,
    by rw [keep _ (by decide),h.branch],by rw [keep _ (by decide),h.target],
    h.room,h.size,h.pre,h.data.move ?_,(keep _ (by decide)).trans h.count,
    (keep _ (by decide)).trans h.next,(keep _ (by decide)).trans h.dst,?_,?_⟩
  · rw [List.length_mapIdx]
    apply Eqr.of_out mem (by omega)
    simp [markArea,markPad]; omega
  · exact h.arr.out mem (by omega) (.inl (by unfold markPad; omega))
  · exact fun p hp => (mem p (fun _ hx => hp _ (List.mem_append_right _ hx))).trans (h.mem p hp)

theorem row_marks_callK (on : Bool) {body site : Word} {cw : BitVec 32} {off : BitVec 21}
    (hb : CodeAt im body rowBodyK)
    (hs : CodeAt im site [(if on then 0xfff00d93#32 else 0x00000d93#32),cw])
    (dec : decodeInstruction cw = some (.base (.JAL .x1 off)))
    (target : site+4+signExtend21 off = body) (even : (site+8) &&& ~~~1#64 = site+8)
    (hp : s.pc = site)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (space : BatchMarkSpace eb links markPad F.length (n+1))
    (right : ∀ j < F.length, (F.getD j default).ri < n) (distinct : (F.map ixs).Nodup)
    (head : s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)))
    (chain : BatchMarkLinks s links (hd1 (withL F y)) (withL F y))
    (data : Lws s eb (storedPairs F))
    (old : Wds s markPad (n+1) (if on then fun _ => 0 else mark (storedPairs F) (y+1))) :
    let c := 11+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = site+8 ∧ RegsPreserved (.x1 :: markRegs) s t ∧
      MemEqOutside (markArea n) s t ∧ t.getReg .x25 = W markPad ∧
      Wds t markPad (n+1) (if on then mark (storedPairs F) (y+1) else fun _ => 0) := by
  obtain ⟨v,set,pv,gv,mv,mask⟩ := row_mode on (by
    rw [← BitVec.add_zero site]; exact CodeAt.sub hs 0 1 (by simp)) hp
  have hf : fetch im v = some (.base (.JAL .x1 off)) := (CodeAt.fetch_at hs 1 cw rfl v pv).trans dec
  let u := (v.setReg .x1 (v.pc+4#64)).setPC (v.pc+signExtend21 off)
  have call : Steps im v 1 1 u := Steps.of_jal_ra hf
  have pu : u.pc = body := by change v.pc+signExtend21 off = body; rw [pv]; exact target
  have gu : RegsPreserved [.x1] v u := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) v _
  have ra : u.getReg .x1 = site+8 := by
    change (v.setReg .x1 (v.pc+4#64)).getReg .x1 = _
    rw [MachineState.getReg_setReg_eq (by decide),pv]; exact bvK1 site rfl
  have mu (p : Word) : u.getMem p = s.getMem p := mv p
  have link : CodeAt im body rowArgs := by
    rw [← BitVec.add_zero body]; exact CodeAt.sub hb 0 7 (by decide)
  have ptr' : (extractWord32 (u.getMem (W (stateAddr i+8))) 0).toNat = eb := by rw [mu]; exact ptr
  obtain ⟨w1,pre,pw,gw,mw,we,wl,wb,wh⟩ := row_args link pu hi hy
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans row))
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans idx)) ptr'
  have eq (p : Word) : w1.getMem p = s.getMem p := (mw p).trans (mu p)
  have st : BatchMarkAt w1 eb links markPad (storedPairs F) (withL (storedPairs F) (y+1)) on := by
    rw [stored_row]
    refine ⟨wh.trans ((mu _).trans head),we,wl,wb,
      (gw _ (by decide)).trans ((gu _ (by decide)).trans mask),?_,links_keep chain (fun _ _ => eq _)⟩
    intro j hj
    unfold lw
    rw [eq]
    exact data j hj
  have len : (storedPairs F).length = F.length := List.length_map _
  have ok : ∀ j < (storedPairs F).length, ((storedPairs F).getD j default).ri < n+1 := by
    rw [len]
    intro j hj
    rw [stored_get hj]
    exact Nat.succ_lt_succ (right j hj)
  have link' : CodeAt im (body+28) batchRowMarkCode := CodeAt.sub hb 7 18 (by decide)
  obtain ⟨t,run,pt,gt,_,words,mem⟩ := batch_row_marks link' (by rw [len]; exact space)
    ok (stored_distinct distinct) w1 pw st (fun j hj => (eq _).trans (old j hj))
  rw [stored_row] at run
  have ret := Steps.of_ret hb 25 rfl t (pt.trans (bvK1 body rfl))
  have x1 : t.getReg .x1 = site+8 :=
    (gt _ (by decide)).trans ((gw _ (by decide)).trans ra)
  have all := (((set.trans call).trans pre).trans run).trans ret
  have cost : 1+1+7+(18*(withL F y).length+1)+1 = 11+18*(withL F y).length := by omega
  rw [cost] at all
  have g1 : RegsPreserved (.x1 :: markRegs) s u := gv.trans gu (by decide) (by decide)
  have g2 : RegsPreserved (.x1 :: markRegs) s w1 := g1.trans gw (fun _ h => h) (by decide)
  have g3 : RegsPreserved (.x1 :: markRegs) s t := g2.trans gt (fun _ h => h) (by decide)
  refine ⟨_,all,by change (t.getReg .x1 &&& ~~~1#64) = _; rw [x1]; exact even,
    fun r hr => g3 r hr,fun p h => (mem p h).trans (eq p),(gt _ (by decide)).trans st.base,words⟩

def rowsCodeK := batchLeftGateCode ++ [0x0700006f#32,0x1cc0006f#32] ++ rowBodyK ++
  [0xfff00d93#32,0xf95ff0ef#32,0x008c8c93#32,0x23c000ef#32] ++ batchLookupUseCodeK ++
  [0x00000d93#32,0xf4dff0ef#32] ++ batchLeftReloadCode ++ batchLeftAdvanceCode ++ [0xf1dff06f#32] ++
  batchUseMarkCode ++ batchFreshCode

theorem row_enterK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+8) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+120 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc skipExitK rfl (CodeAt.sub hc 2 1 (by decide)) s hp trivial,
    bv_reloc_off pc 8 4208 120 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_exitK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+12) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+472 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc leaveRowsK rfl (CodeAt.sub hc 3 1 (by decide)) s hp trivial,
    bv_reloc_off pc 12 4556 472 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_prepareK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK) (hp : s.pc = pc+128)
    (addr : s.getReg .x25 = W markPad) (align : eb%8 = 0)
    (bound : eb+24*L.es.length ≤ MEMORY_BYTES) (valid : y < L.es.length)
    (base : s.getReg .x10 = W eb) (idx : s.getReg .x12 = W (y+1))
    (ents : EntsAt s eb (L.es.mapIdx (record tl)))
    {ra mm bb : Nat} (hm : 0 < mm) (hu : mm ≤ 2^20) (bba : bb % 8 = 0) (row : Packed.RowAt s ra mm bb)
    (rbase : s.getReg .x9 = W ra) (side : s.getReg .x17 = 0) (hv : InMerkle (L.at' y) ∨ mm = 1) :
    ∃ t, Steps im s 24 36 t ∧ t.pc = pc+136 ∧ t.getReg .x4 = W (eb+24*y) ∧
      t.getReg .x6 = W (Packed.slot bb ((L.at' y).toNat % mm) 1) ∧
      t.getReg .x25 = W (markPad+8) ∧ RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x25,.x28] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have inc := symRun_reloc markInc rfl (CodeAt.sub hc 32 1 (by decide)) s hp trivial
  let v := markInc.res.st.toState s (markInc.res.pc.eval s + ((pc+128)-4096#64))
  have gv : RegsPreserved [.x25] s v := SymState.regsPreserved rfl s _
  have pv : v.pc = pc+132 := bv_reloc_off pc 128 4100 132 rfl
  have mv : ∀ p, v.getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  let stored := PSt.tip (L.es.mapIdx (record tl))
  have len : stored.es.length = L.es.length := by simp [stored,PSt.es]
  have val : stored.at' y = L.at' y := by
    change ((L.es.mapIdx (record tl)).getD y default).v = (L.es.getD y default).v
    simp [List.getD_eq_getElem?_getD,valid,record]
  have site : CodeAt im (pc+132) [0x23c000ef#32] := CodeAt.sub hc 33 1 (by decide)
  have rowv : Packed.RowAt v ra mm bb := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mv]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have entsv : EntsAt v eb (L.es.mapIdx (record tl)) := by
    intro k hk
    simpa only [EntAt,Val,lw,mv] using ents k hk
  obtain ⟨t,run,pt,_,x4,x6,_,gt,mt⟩ := left_callK site (off := 572#21) rfl (bvK1 pc rfl)
    (by rw [bvK1 pc (show (132:Word)+4 = 136 from rfl)]; exact even_offK hc 136 rfl (by decide))
    lb v pv stored align (by rw [len]; exact bound) (by rw [len]; exact valid)
    ((gv _ (by decide)).trans base) ((gv _ (by decide)).trans idx) entsv hm hu (by decide) bba rowv
    ((gv _ (by decide)).trans rbase) ((gv _ (by decide)).trans side) (by rw [val]; exact hv)
  rw [val] at x6
  refine ⟨t,inc.trans run,pt.trans (bvK1 pc rfl),x4,x6,?_,gv.trans gt (by decide) (by decide),
    fun p => (mt p).trans (mv p)⟩
  rw [gt _ (by decide)]
  change s.getReg .x25+8#64 = _
  rw [addr]; rfl

theorem row_resumeK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+200)
    (align : eb%8 = 0) (bound : eb+24*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = W eb) (idx : s.getReg .x12 = W (y+1))
    (chain : Chain 32 s eb (y::U)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc ∧
      t.getReg .x10 = W eb ∧ t.getReg .x12 = W (hd1 U) ∧
      Chain 32 t eb U ∧ RegsPreserved [.x10,.x12,.x15,.x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  refine batch_left_resume_run (entry := pc+200) (w := 0xf1dff06f)
    (off := BitVec.ofInt 21 (-228)) (CodeAt.sub hc 50 1 (by decide)) ?_ ?_ rfl ?_
    s hp U align bound base idx chain
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 51 6 (by decide)
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 57 1 (by decide)
  · rw [BitVec.add_assoc,BitVec.add_assoc]; exact BitVec.add_zero _

theorem RowGate.prepareK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK) (hp : s.pc = pc+8)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowGate orig pq i cap F a b s (y::U) remaining es J)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) :
    ∃ t, Steps im s (36+18*(withL F y).length) (48+18*(withL F y).length) t ∧ t.pc = pc+136 ∧
      RowLive orig pq i cap F b t remaining es J ∧
      t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W remaining ∧ t.getReg .x4 = W (d3.entry (2*i)+24*y) ∧
      t.getReg .x6 = W (Packed.slot (d3.bucket i) ((a.1.at' y).toNat % m) 1) ∧
      t.getReg .x25 = W (markPad+8) ∧ enabled t F b y := by
  obtain ⟨u,go,pu,gu,mu⟩ := row_enterK hc hp
  have hu := RowGate.same d gu mu h
  have hidx := (gu _ (by decide : Reg.x12 ∉ ([] : List Reg))).trans idx
  have read := d.read hu.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (hu.tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have body : CodeAt im (pc+16) rowBodyK := CodeAt.sub hc 4 26 (by decide)
  have site : CodeAt im (pc+120) [(if true then 0xfff00d93#32 else 0x00000d93#32),0xf95ff0ef#32] :=
    CodeAt.sub hc 30 2 (by decide)
  obtain ⟨v,set,pv,gv,mv,addr,words⟩ := row_marks_callK true body site (off := 2097044#21) rfl
    (by rw [bvK1 pc (show (120:Word)+4 = 124 from rfl)]; exact bvK1 pc rfl)
    (by rw [bvK1 pc (show (120:Word)+8 = 128 from rfl)]; exact even_offK hc 128 rfl (by decide)) pu
    g.high (by omega) hu.here.row hidx read.ptr d.space d.valid d.distinct hd chain read.data hu.zero
  have hv := hu.toRowLive.moveK d gv (by decide) mv
  have rv := d.read hv.mem
  obtain ⟨tl',left'⟩ := rv.left
  have bound : d3.entry (2*i)+24*a.1.es.length ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  have vi := (gv _ (by decide)).trans hidx
  obtain ⟨_,_,uq⟩ := d.queued
  obtain ⟨t,load,pt,base,slot6,pad,gt,mt⟩ := row_prepareK hc lb (pv.trans (bvK1 pc rfl))
    addr g.left bound valid ((gv _ (by decide)).trans hu.base) vi left'.data uq.bounds.positive uq.bounds.le
    uq.bounds.align rv.row hv.here.row hv.side (.inl (d.merkle y valid))
  have all := (go.trans set).trans load
  rw [show 1+(11+18*(withL F y).length)+24 = 36+18*(withL F y).length by omega,
    show 1+(11+18*(withL F y).length)+36 = 48+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,hv.moveK d gt (by decide) (fun p _ => mt p),(gt _ (by decide)).trans vi,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ((gu _ (by decide)).trans quota)),
    base,slot6,pad,fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.resumeK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+192)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pq i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) (old : enabled s F b y) :
    let c := 19+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc ∧ BatchLeftAt (RowGate orig pq i cap F a b) t U remaining es J := by
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have body : CodeAt im (pc+16) rowBodyK := CodeAt.sub hc 4 26 (by decide)
  have site : CodeAt im (pc+192) [(if false then 0xfff00d93#32 else 0x00000d93#32),0xf4dff0ef#32] :=
    CodeAt.sub hc 48 2 (by decide)
  obtain ⟨u,set,pu,gu,mu,_,words⟩ := row_marks_callK false body site (off := 2096972#21) rfl
    (by rw [bvK1 pc (show (192:Word)+4 = 196 from rfl)]; exact bvK1 pc rfl)
    (by rw [bvK1 pc (show (192:Word)+8 = 200 from rfl)]; exact even_offK hc 200 rfl (by decide)) hp
    g.high (by omega) h.here.row idx read.ptr d.space d.valid d.distinct hd chain read.data old
  have hu := h.moveK d gu (by decide) mu
  obtain ⟨tl',left'⟩ := (d.read hu.mem).left
  have bound : d3.entry (2*i)+24*(y+1) ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  obtain ⟨t,go,pt,base,head,_,gt,mt⟩ := row_resumeK hc (pu.trans (bvK1 pc rfl)) g.left
    bound hu.left ((gu _ (by decide)).trans idx) (suffix_chain left'.chain tail)
  have all := set.trans go
  rw [show 11+18*(withL F y).length+8 = 19+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,head,(gt _ (by decide)).trans ((gu _ (by decide)).trans quota),
    hu.moveK d gt (by decide) (fun p _ => mt p),(List.suffix_cons _ _).trans tail,base,
    fun j hj => (mt _).trans (words j hj)⟩

theorem scan_run_countedK {d : FreshPlan} {fresh entry : Word} (hc : CodeAt im pc batchLookupUseCodeK)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (even : (pc+16) &&& ~~~1#64 = pc+16)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (buckets : BatchBuckets s b m d.R d.r R)
    (addr : s.getReg .x6 = BitVec.ofNat 64 (Packed.slot b ((d.l.at' d.x).toNat % m) 1))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (1+(74*min q Y.length+2)) fun t z _ calls => calls ≤ min q Y.length ∧
        t.pc = pc+56 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  have bound := hd.output.2.1
  have sep := hd.right.2.2.2.2.2
  unfold FreshPlan.destEnd at bound sep
  have run := batchLookupUseWithinK true hc
    (htCtx 3 0 ends) d.k d.i d.l d.r d.F (Growing d s) (reuse_pair_counted markCode joinCode even hd src ends ma)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g mem hd)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g (fun p _ => mem p) hd)
    hm ba be da hd.right.1 hd.right.2.2.2.1 R valid q out es s hp (by omega) room size
    (by omega) buckets addr dstReg slab left quota target array parent
  exact (Wk.Amt.inv run (use_size _ _ _ _ _ _ _ _ _ size)).mono le_rfl
    fun _ _ _ _ _ ⟨⟨paid,pt,res⟩,le⟩ => ⟨paid,pt,le,res⟩

theorem RowLive.scan_countedK (hc : CodeAt im pc rowsCodeK) (hq : pq+172 = pc) (hp : s.pc = pc+136)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pq i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (addr : s.getReg .x6 = W (Packed.slot (d3.bucket i) ((a.1.at' y).toNat % m) 1))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (3+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc+192 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pq i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  obtain ⟨_,_,u⟩ := d.queued
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  let D := plan i k x cap a b F y
  have source : D.Source s (pq+436) := by
    refine ⟨h.here,read.tree,read.hdr,base,h.radix,stored_value left.data valid,
      read.right,pad,h.branch,?_⟩
    intro j hj
    change s.getMem (W (markPad+8+8*j)) = W (mark F y j)
    rw [show markPad+8+8*j = markPad+8*(j+1) by omega,← stored_mark F y j]
    exact old (j+1) (Nat.succ_lt_succ hj)
  have init : Growing D s s es :=
    ⟨h.pre,show es.length ≤ F.length+cap by have := h.room; have := h.size; omega,
      h.count,h.next,h.data,fun _ _ => rfl,fun _ _ => rfl⟩
  have lookup : CodeAt im (pc+136) batchLookupUseCodeK := CodeAt.sub hc 34 14 (by decide)
  have em : pc+232 = pq+404 := by rw [← hq]; exact bvK1 pq rfl
  have ef : pc+264 = pq+436 := by rw [← hq]; exact bvK1 pq rfl
  have marks : CodeAt im (pq+404) batchUseMarkCode := by
    rw [← em]; exact CodeAt.sub hc 58 8 (by decide)
  have fresh : CodeAt im (pq+436) batchFreshCode := by
    rw [← ef]; exact CodeAt.sub hc 66 52 (by decide)
  have even : (pc+136+16) &&& ~~~1#64 = pc+136+16 := by
    rw [bvK1 pc (show (136:Word)+16 = 152 from rfl)]; exact even_offK hc 152 rfl (by decide)
  have g := u.bounds
  have bound : d3.bucket i+8*m ≤ MEMORY_BYTES := by have := g.stop; unfold MEMORY_BYTES; omega
  have run := scan_run_countedK lookup marks fresh even (d.safe valid) source ends (by change (markPad+8)%8 = 0; decide)
    d.geometry.2.2.1 g.positive g.align bound b.2.2 u.valid remaining J es hp h.room h.size
    read.buckets addr h.dst h.right idx quota h.target h.arr init
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only [plan] at run
  refine run.mono (by omega) ?_
  rintro t z c calls _ ⟨paid,pt,size,grow,len,cur⟩
  change z.2.length = J.length+min remaining Y.length at len
  rw [show remaining-min remaining Y.length = remaining-Y.length by omega] at cur
  obtain ⟨live,keep⟩ := h.advance d old (by have := h.room; omega) size grow cur
  exact ⟨paid,pt.trans (bvK1 pc rfl),len,live,cur.left,cur.count,keep⟩

theorem RowGate.step_countedK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK)
    (hq : pq+172 = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pq i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (71+36*(withL F y).length+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pq i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  obtain ⟨u,pre,pu,live,idx,quota,base,slot6,pad,old⟩ :=
    h.state.prepareK hc lb hp d h.head h.quota
  have run := live.scan_countedK hc hq pu d ends h.state.tail idx quota base slot6 pad old
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only
  rw [show 71+36*(withL F y).length+74*min remaining Y.length =
    (49+18*(withL F y).length)+(3+74*min remaining Y.length+(19+18*(withL F y).length)) by omega]
  apply Amt.steps pre (by omega) (by omega)
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,len,done,vx,vq,words⟩
  obtain ⟨t,post,pt,next⟩ := done.resumeK hc pv d h.state.tail vx vq words
  change c ≤ 3+74*min remaining Y.length at cost
  rw [show 3+74*min remaining Y.length+(19+18*(withL F y).length)-c =
    (19+18*(withL F y).length)+(3+74*min remaining Y.length-c) by omega]
  exact Amt.steps post le_rfl le_rfl (Amt.pure ⟨paid,pt,len,next⟩)

def rowsBillK (a : Top.Child) (cap : Nat) (F : List PEnt) :=
  3+73*a.2.2.length+36*F.length+74*cap

theorem rows_run_countedK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK)
    (hq : pq+172 = pc) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pq i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBillK a cap F)
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+472 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pq i cap F b t quota z.1 z.2 := by
  obtain ⟨_,_,u⟩ := d.queued
  have gate : CodeAt im pc batchLeftGateCode := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 2 (by decide)
  have run := batchLeftMeter (htCtx 3 0 ends) k x m a.1 b.1 F b.2.2
    (fun y => 71+36*(withL F y).length) 74 (RowGate orig pq i cap F a b)
    (fun _ _ _ _ _ _ => RowGate.same d)
    true (fun _ _ _ _ _ _ _ => RowGate.step_countedK hc lb hq d ends) gate a.2.2
    (fun y hy => by have := u.left.valid y hy; have := d.leftSize; omega)
    cap (by have := d.small; omega) F [] s hp h
  have budget := batch_left_budget (F := F) u.left.distinct 71 36 74 cap
    (pairsP m a.1 b.1 a.2.2 b.2.2).length
  simp only [← Nat.add_assoc] at run
  have inv := batch_use_indices (htCtx 3 0 ends) k x m cap a.1 b.1 a.2.2 b.2.2 F
    d.distinct u.left.distinct nd
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  unfold rowsBillK
  refine Amt.bind (Wk.Amt.inv run inv) (by omega) ?_
  rintro v z c calls cost ⟨⟨paid,pv,_,tail,_,gate⟩,distinct,valid,_⟩
  obtain ⟨t,exit,pt,gt,mt⟩ := row_exitK hc pv
  have done := RowGate.same d gt mt gate.state
  have le : 1 ≤ 3+73*a.2.2.length+36*F.length+74*cap-c := by omega
  rw [show 3+73*a.2.2.length+36*F.length+74*cap-c =
    1+(3+73*a.2.2.length+36*F.length+74*cap-c-1) by omega]
  exact Amt.steps exit le_rfl le_rfl (Amt.pure ⟨paid.trans (min_le_left ..),pt,distinct,valid,_,done.toRowLive⟩)

theorem row_loadK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap)
    (count : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧
      RegsPreserved [.x3,.x10,.x12,.x17,.x19,.x20,.x21,.x23,.x26] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x3 = s.getReg .x21 ∧
      t.getReg .x19 = s.getReg .x10 ∧ t.getReg .x10 = s.getReg .x21 ∧
      t.getReg .x12 = s.getReg .x24 ∧ t.getReg .x17 = 0 ∧ t.getReg .x23 = 135 ∧
      t.getReg .x26 = W cap ∧ t.getReg .x20 = W n ∧ t.getReg .x21 = W eb := by
  have link : CodeAt im pc (rowsSetup.take 9) := by
    have h := CodeAt.sub hc 0 9 (by decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have run := symRun_reloc rowLoad rfl link s hp (by
    simp only [Result.obligs,rowLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,fun _ => rfl,
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,rowLoad.res,RegFile.get,E.eval,BinOp.eval,
    row,W,bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24]
  all_goals
    first | rw [← limit] | rw [← count,countAt] | rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem row_ptrsK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc+36)
    (count : s.getReg .x20 = W n) (ptr : s.getReg .x21 = W eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+68 ∧ RegsPreserved [.x6,.x21,.x22] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x22 = W (candidates eb) ∧
      t.getReg .x21 = W (eb+24*n) := by
  have run := symRun_reloc rowPtrs rfl (CodeAt.sub hc 9 8 (by decide)) s hp trivial
  refine ⟨_,run,bv_reloc_off pc 36 4128 68 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · refine Eq.trans ?_ (candidate_index _ ptr bound)
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,BinOp.eval]
    exact BitVec.add_comm _ _
  · have sh (a : Nat) : W a <<< 3 = W (8*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    have twice (a : Nat) : W a <<< 1 = W (2*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),count,ptr,twice]
    rw [show W (2*n) + W n = W (2*n+n) from bv_ofNat_add _ _,sh,W,bv_ofNat_add]
    congr 1; omega

theorem row_targetsK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc+68) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+80 ∧ RegsPreserved [.x30,.x31] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x30 &&& ~~~1#64 = pc+80+264 ∧
      t.getReg .x31 &&& ~~~1#64 = pc+80+232 := by
  let v := (s.setReg .x31 (s.pc+4)).setPC (pc+72)
  have hf : fetch im s = some (.base (.JAL .x31 4)) := (CodeAt.fetch_at hc 17 _ rfl s hp).trans rfl
  have step : ordinaryStep s (.base (.JAL .x31 4)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,hp,BitVec.add_assoc]
    rfl
  have go : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have gv : RegsPreserved [.x31] s v :=
    setReg_regsPreserved (clob := [.x31]) (rd := .x31) (by decide) s (s.pc+4)
  have run := symRun_reloc rowTargetsK rfl (CodeAt.sub hc 18 2 (by decide)) v rfl trivial
  have g : RegsPreserved [.x30,.x31] v
      (rowTargetsK.res.st.toState v (rowTargetsK.res.pc.eval v + ((pc+72)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,go.trans run,bv_reloc_off pc 72 4104 80 rfl,gv.trans g (by decide) (fun _ x => x),
    fun _ => rfl,?_,?_⟩
  · change (s.pc+4+272#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+344)%2^64%2=0; omega
  · change (s.pc+4+240#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+312)%2^64%2=0; omega

def rowBaseK (pc : Word) : Word := pc+0xffffffffffffffa4#64

theorem row_baseK (pc : Word) : rowBaseK pc+172 = pc+80 := bvK1 pc rfl

theorem RowInputs.setupK (hc : CodeAt im pc rowsSetupK) (hp : orig.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) :
    ∃ t, Steps im orig 20 20 t ∧ t.pc = pc+80 ∧
      BatchLeftAt (RowGate orig (rowBaseK pc) i cap F a b) t a.2.2 cap F [] := by
  obtain ⟨_,_,u⟩ := d.queued
  obtain ⟨w,load,pw,gw,mw,left,right,base,idx,side,rad,quota,count,ptr⟩ :=
    row_loadK hc hp u.bounds.high u.here.row d.slab.limit d.slab.count d.slab.ptr
  have bound : d3.entry i < MEMORY_BYTES := by
    have := d.geometry.2.1
    unfold MEMORY_BYTES; omega
  obtain ⟨v,ptrs,pv,gv,mv,dst,next⟩ := row_ptrsK hc pw count ptr bound
  obtain ⟨t,targets,pt,gt,mt,branch,target⟩ := row_targetsK hc pv
  have same (j : Word) : t.getMem j = orig.getMem j := (mt j).trans ((mv j).trans (mw j))
  have g : RegsPreserved [.x6,.x21,.x22,.x30,.x31] w t := gv.trans gt (by decide) (by decide)
  have eb : pc+80+264 = rowBaseK pc+436 :=
    (bvK1 pc (show (80:Word)+264 = 344 from rfl)).trans (bvK1 pc (show (0xffffffffffffffa4:Word)+436 = 344 from rfl)).symm
  have et : pc+80+232 = rowBaseK pc+404 :=
    (bvK1 pc (show (80:Word)+232 = 312 from rfl)).trans (bvK1 pc (show (0xffffffffffffffa4:Word)+404 = 312 from rfl)).symm
  refine ⟨t,(load.trans ptrs).trans targets,pt,(g _ (by decide)).trans (idx.trans u.head),
    (g _ (by decide)).trans quota,⟨(u.here.keep gw (by decide)).keep g (by decide),
    (g _ (by decide)).trans (gw _ (by decide)),(g _ (by decide)).trans (left.trans u.base),
    (g _ (by decide)).trans (right.trans u.slab),(g _ (by decide)).trans side,
    (g _ (by decide)).trans rad,branch.trans eb,target.trans et,by simp,by simp,List.prefix_rfl,
    d.slab.data.move (fun _ _ _ => same _),(g _ (by decide)).trans count,
    (gt _ (by decide)).trans next,(gt _ (by decide)).trans dst,?_,fun p _ => same p⟩,
    List.suffix_refl _,(g _ (by decide)).trans (base.trans u.base),
    fun j hj => (same _).trans (d.marks j hj)⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero _ hj)

def useCodeK := rowsSetupK ++ rowsCodeK ++ publishCode
theorem use_run_countedK (hc : CodeAt im pc useCodeK) (lb : CodeAt im (pc+784) leftBodyK) (hp : s.pc = pc)
    (d : RowInputs s i m cap k x n F a b) (ends : List (List Node)) (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (20+(rowsBillK a cap F+5))
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+572 ∧ RowDone s t i cap n F b z.1 z.2 := by
  have setup : CodeAt im pc rowsSetupK := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 20 (by decide)
  have body : CodeAt im (pc+80) rowsCodeK := CodeAt.sub hc 20 118 (by decide)
  have stores : CodeAt im (pc+552) publishCode := CodeAt.sub hc 138 5 (by decide)
  have lb' : CodeAt im (pc+80+704) leftBodyK := by
    rw [bvK1 pc (show (80:Word)+704 = 784 from rfl)]; exact lb
  obtain ⟨u,go,pu,gate⟩ := d.setupK setup hp
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind (rows_run_countedK body lb' (row_baseK pc) pu d ends gate nd) (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,distinct,valid,quota,h⟩
  obtain ⟨t,save,pt,done⟩ := h.finish stores (pv.trans (bvK1 pc rfl)) d distinct valid
  rw [show rowsBillK a cap F+5-c = 5+(rowsBillK a cap F-c) by omega]
  exact Amt.steps save le_rfl le_rfl (Amt.pure ⟨paid,pt.trans (bvK1 pc rfl),done⟩)
end F1RowsK

/-- Yukon F1 (ours): the two words of a `scheduleK` copy that reach outside it, as parameters with their decodings:
the queue glue's `beq x8,x6` to the root input (`q`; the keygen's was 0xb26402e3) and the order subroutine's
`jal x1` to the selector's `CODE_sort` (`s`; the keygen's was 0xe50ff0ef). -/
structure KWords where
  q : BitVec 32
  qoff : BitVec 13
  qdec : decodeInstruction q = some (.base (.BEQ .x8 .x6 qoff))
  s : BitVec 32
  soff : BitVec 21
  sdec : decodeInstruction s = some (.base (.JAL .x1 soff))

section F1ScheduleK
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {leave : BitVec 32} {w : KWords} {F : List PEnt} {base sp : Word}
  {A B : PSt} {nx : Nat} {y : Nat} {U J : List Nat} {remaining : Nat} {pairs : List (Nat × Nat)} {z : Nat}

/-- The sorter entry reached by the order subroutine's call `w.s` at `p+52` (Yukon K5b: `orderCodeK` sits at the end of
the schedule; keygen schedule cuts: RKursatV, submission b9562a43). -/
def sortSiteK (w : KWords) (p : Word) : Word := p + 52 + signExtend21 w.soff

def joinBillK (i m cap start st : Nat) (a b : Top.Child) :=
  77*(cap-start)+167*(a.2.1+b.2.1-st)+16 +
  (arrangeBill i m+56*b.2.2.length+7+28+3*(a.1.es.length+b.1.es.length)+12*cap) +
  (20+(3+73*a.2.2.length+36*cap+74*cap+5))

theorem join_priceK {pairs : List (Nat × Nat)} (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (lc : d3.capacity (2*i) = l.cap) (rc : d3.capacity (2*i+1) = r.cap)
    (ca : Completed s (2*i) L a) (cb : Completed s (2*i+1) R b)
    (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R +
      (19+joinBillK i m cap es.length st a b)))) ≤
        traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have maxm := inner_modulus il hi
  have la := ca.length
  have lb := cb.length
  have sa := ca.small
  have sb := cb.small
  have al := ca.fit
  have bl := cb.fit
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  unfold reserve at ha hb
  simp only [joinBillK,arrangeBill,sortBill,lc,rc]
  split_ifs at al bl <;> omega

def orderHeadK : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32]

/-- Yukon F1: the sorter call is the parameter word `w.s`. -/
def orderCodeK (w : KWords) : List (BitVec 32) := orderHeadK ++ [w.s] ++ batchUsableCode ++ [0x000d8067#32]

shrincs_block orderLoadK := symRun {} (orderHeadK.take 3) 0x1000#64 3

shrincs_block orderSetupK := symRun {} ((orderHeadK.drop 3).take 10) 0x1000#64 10

theorem order_loadK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc ((orderCodeK w).take 3) := by
    simpa using CodeAt.sub hc 0 3 (by change _ ≤ 30; decide)
  have run := symRun_reloc orderLoadK rfl link s hp (by
    simp only [Result.obligs,orderLoadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoadK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

theorem order_setupK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteK w pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetupK rfl (CodeAt.sub hc 3 10 (by change _ ≤ 30; decide)) s hp trivial
  let v := orderSetupK.res.st.toState s (orderSetupK.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := w.soff) ((CodeAt.fetch_at hc 13 w.s rfl v pv).trans w.sdec)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 w.soff = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_returnK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem order_runK (hc : CodeAt im pc (orderCodeK w)) (sa : CodeAt im (sortSiteK w (pc)) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_loadK hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setupK hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by change _ ≤ 30; decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_returnK hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen order subroutine sits at the end of the schedule, at `p`. -/
structure OrderAtK (im : Image) (w : KWords) (p : Word) : Prop where
  code : CodeAt im p (orderCodeK w)
  sort : CodeAt im (sortSiteK w p) CODE_sort
  left : CodeAt im (p+120) leftBodyK

/-- The two `jal x27` calls reach `orderCodeK` at `pc+984` (Yukon K5b); the second call returns straight to
the parent block. -/
def arrangeCodeK : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x3d000def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x3c000def#32] ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

shrincs_block toFirstK := symRun {} (arrangeCodeK.take 2) 0x1000#64 2

shrincs_block toSecondK := symRun {} ((arrangeCodeK.drop 3).take 3) 0x1000#64 3

shrincs_block toParentK := symRun {} ((arrangeCodeK.drop 7).take 7) 0x1000#64 7

shrincs_block limitsK := symRun {} ((arrangeCodeK.drop 14).take 4) 0x1000#64 4

theorem to_firstK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirstK rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_secondK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecondK rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecondK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecondK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem call_orderK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+984 := by
    rcases hp with h|h
    · exact ⟨976,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨960,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+984)
  have step : ordinaryStep s (.base (.JAL .x27 off)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,target]
  have run : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have ret : v.getReg .x27 &&& ~~~1#64 = s.pc+4 := by
    change (s.pc+4) &&& ~~~1#64 = _
    apply bv_and_not_one_of_even
    have := hc.2.1
    rcases hp with h|h
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+12)%2^64%2=0; omega
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+28)%2^64%2=0; omega
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_runK sa.code sa.sort (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+56 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  have run := symRun_reloc toParentK rfl (CodeAt.sub hc 7 7 (by decide)) s hp (by
    simp only [Result.obligs,toParentK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s
      (toParentK.res.st.toState s (toParentK.res.pc.eval s + ((pc+28)-4096#64))) :=
    SymState.regsPreserved rfl s _
  refine ⟨_,run,bv_reloc_off pc 28 4124 56 rfl,g,fun _ => rfl,
    ⟨id,?_,tbl⟩,?_,rfl,rfl,rfl,rfl⟩
  · change (s.getReg .x8 <<< 6) + s.getReg .x18 = _
    rw [id,tbl,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 0).zeroExtend 64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i+1)) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W]

theorem clear_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+56)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+84 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limitsK rfl (CodeAt.sub hc 14 4 (by decide)) s hp (by
    simp only [Result.obligs,limitsK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limitsK.res.st.toState s (limitsK.res.pc.eval s + ((pc+56)-4096#64))
  have pv : v.pc = pc+72 := bv_reloc_off pc 56 4112 72 rfl
  have gv : RegsPreserved [.x6,.x7] s v := SymState.regsPreserved rfl s _
  have addr : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 = W bucket := by
    rw [base,W,bv_ofNat_add (stateAddr i) 8,← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have len : (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 = W m := by
    rw [base,← row.modulus]
    apply BitVec.eq_of_toNat_eq
    simp
  have last : v.getReg .x7 = W (bucket+8*m) := by
    change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
      ((extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 <<< 3) = _
    rw [addr,len]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have link : CodeAt im (pc+72) clearCode := CodeAt.sub hc 18 3 (by decide)
  obtain ⟨t,run,pt,_,g,zero,mem⟩ := clear_run link m hm bucket _ ba be rfl v pv addr last
  rw [BitVec.add_assoc] at pt
  exact ⟨t,setup.trans run,pt,gv.trans g (by decide) (by decide),zero,fun p out => mem p out⟩

theorem order_bothK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_firstK hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_orderK hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
  rw [pu,BitVec.add_assoc] at pv
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := left.space
  rw [Setup.top_bounds.1] at bound
  have val : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (val.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have msv : MemEqOutside (orderWrites (2*i) a.1.es.length) s v :=
    fun p out => (mv p out).trans (mu p)
  have rows : Eqr s v 0x40000 0x60000 := Eqr.of_out msv (by decide)
    (by simp [orderWrites]; omega)
  have ptr := (rows (stateAddr (2*i)+8) (by first | omega | unfold stateAddr; omega) (by first | omega | unfold stateAddr; omega))
  obtain ⟨w,second,pw,gw,mw,rw,slab,head⟩ :=
    to_secondK hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_orderK hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
  rw [pw,BitVec.add_assoc] at pt
  have eq : Eqr v t (d3.entry (2*i)) (d3.entry (2*i)+24*a.1.es.length) := by
    have e := Eqr.of_out (x := d3.entry (2*i)) (y := d3.entry (2*i)+24*a.1.es.length)
      mt (by omega) (by simp [orderWrites]; omega)
    exact fun p h1 h2 => (e p h1 h2).trans (mw _)
  have chain : LeftList v (2*i) tl a := ⟨lv.data,lv.upper,lv.chain,lv.distinct,lv.valid⟩
  have g : RegsPreserved pairRegs s v := gu.trans gv (by decide) (by decide)
  have g' : RegsPreserved pairRegs v t := gw.trans gt (by decide) (by decide)
  refine ⟨t,_,((first.trans ls).trans second).trans rs,by omega,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,chain.move eq,rt,
    (gt _ (by decide)).trans rw,(gt _ (by decide)).trans slab,
    (gt _ (by decide)).trans (head.trans lv.head)⟩
  intro p out
  refine ((mt p ?_).trans (mw p)).trans (msv p ?_)
  all_goals
    simp only [pairWrites,orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    tauto

theorem TwoLists.finishK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (h : TwoLists s i tl tr a b) (g : Bounds i m a b)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1))
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i)) :
    ∃ t, Steps im s (7+(4+3*m)) (7+(4+3*m)) t ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t ∧
      Arranged t i m tl tr a b := by
  have hi := g.high
  have hm : MEMORY_BYTES = 2^24 := rfl
  have be := g.stop
  have lo := g.above
  have last := g.last
  have sep := g.sep
  have root := Setup.top_bounds.1
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parentK hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parentK hc pu g.positive g.align (by omega)
    (row_move hi row (fun _ _ _ => mu _)) here.row
  have mem : MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t :=
    fun p out => (mt p out).trans (mu p)
  have same : Eqr s t 0 (d3.bucket 1) := Eqr.of_out mem (by omega) (by simp; omega)
  have regs : RegsPreserved pairRegs s t := gu.trans gt (by decide) (by decide)
  refine ⟨t,prep.trans run,pt,regs,mem,g,⟨(regs _ (by decide)).trans id,
    (gt _ (by decide)).trans here.row,(regs _ (by decide)).trans tbl⟩,
    row_move hi row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),
    h.right.data.congr ?_,h.right.distinct,h.right.valid,
    (gt _ (by decide)).trans slab,(gt _ (by decide)).trans scan,(gt _ (by decide)).trans side,
    (gt _ (by decide)).trans ((gu _ (by decide)).trans h.right.last),
    (gt _ (by decide)).trans (base.trans h.ptr),(gt _ (by decide)).trans (head.trans h.head),
    ?_,clear⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  · intro j hj
    have room := g.room
    rw [MachineState.getHalfword,mem]
    · exact h.right.indices j hj
    simp only [List.mem_singleton,forall_eq,W]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem arrange_runK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ arrangeBill i m ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Arranged t i m tl tr a b := by
  have g := bounds (a := a) (b := b) il hi md sep right rc
  obtain ⟨u,n,run,price,pu,gu,mu,lists⟩ :=
    order_bothK (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finishK hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

theorem Arranged.buildK (hc : CodeAt im pc batchBuildCodeK) (lb : CodeAt im (pc+1012) leftBodyK) (hp : s.pc = pc)
    (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (40*b.2.2.length+1) (55*b.2.2.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  let stored := PSt.tip (b.1.es.mapIdx (record tr))
  have len : stored.es.length = b.1.es.length := by simp [stored,PSt.es]
  have val (j : Nat) : (stored.es.getD j default).v = (b.1.es.getD j default).v := by
    change ((b.1.es.mapIdx (record tr)).getD j default).v = _
    by_cases hj : j < b.1.es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  have g := h.bounds
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hi := g.high
  have lo := g.first
  have sep := g.sep
  have bound := g.stop
  have endR := g.last
  have above := g.above
  have root := Setup.top_bounds.1
  have be : d3.bucket i+8*m ≤ MEMORY_BYTES := by omega
  have ok (j : Nat) (hj : j ∈ b.2.2.reverse) :
      j < stored.es.length ∧ (InMerkle (stored.at' j) ∨ m=1) := by
    have lt := h.valid j (List.mem_reverse.mp hj)
    refine ⟨len.symm ▸ lt,.inl ?_⟩
    change InMerkle (stored.es.getD j default).v
    rw [val]
    exact node_at wf lt
  obtain ⟨t,run,pt,gt,mem,pay,_,buckets⟩ :=
    batch_build_runK hc lb g.positive g.le g.align be g.right stored (by rw [len]; omega)
      (by rw [len]; exact g.small) (by unfold stateAddr; omega) b.2.2.reverse []
      (by simpa using h.distinct) ok (by simp) s hp 0xf52000 _ (by decide)
      (by rw [List.length_reverse]) g.room (.inr (by omega)) h.scan h.last
      (by simpa only [List.length_reverse] using h.indices) h.row h.here.row h.slab h.side h.right
      (batch_buckets_clear g.align be h.clear)
  rw [List.length_reverse] at run
  rw [len] at mem pay
  rw [List.reverse_reverse,List.append_nil] at buckets
  have same : Eqr s t 0 (d3.entry (2*i+1)) :=
    Eqr.of_out mem (by omega) (by simp; omega)
  refine ⟨t,run,pt,gt.mono (by decide),?_,g,⟨(gt _ (by decide)).trans h.here.id,
    (gt _ (by decide)).trans h.here.row,(gt _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),?_,h.valid,
    (gt _ (by decide)).trans h.slab,(gt _ (by decide)).trans h.base,
    (gt _ (by decide)).trans h.head,?_⟩
  · intro p out
    apply mem
    simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    exact ⟨out.2.2.1,out.1⟩
  · intro j hj
    obtain ⟨h0,h1,h2,_⟩ := pay j (by simpa using hj)
    simp only [EntAt,Val,h0,h1,h2]
    exact h.right j hj
  · simpa only [BatchBuckets,inResidue,val] using buckets

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): `addi x6,x0,1; beq x8,x6,root input`; Yukon F1: the `beq` is the parameter word `w.q`. -/
def queueCodeK (w : KWords) :=
  arrangeCodeK ++ [0x00100313#32,w.q] ++ batchBuildCodeK

shrincs_block queueSetK := symRun {} [0x00100313#32] 0x1000#64 1

theorem queue_arrangeK (hc : CodeAt im pc (queueCodeK w)) : CodeAt im pc arrangeCodeK := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 21 (by change _ ≤ 41; decide)

theorem Arranged.branchK (hc : CodeAt im pc (queueCodeK w)) (hp : s.pc = pc+84)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 1 then pc+88+signExtend13 w.qoff else pc+92) ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+84) [0x00100313#32] :=
    CodeAt.sub hc 21 1 (by change _ ≤ 41; decide)
  have run := symRun_reloc queueSetK rfl link s hp trivial
  let u := queueSetK.res.st.toState s (queueSetK.res.pc.eval s + ((pc+84)-4096#64))
  have pu : u.pc = pc+88 := bv_reloc_off pc 84 4100 88 rfl
  let t := u.setPC (if u.getReg .x8 == u.getReg .x6 then u.pc + signExtend13 w.qoff else u.pc + 4#64)
  have hf : fetch im u = some (.base (.BEQ .x8 .x6 w.qoff)) :=
    (CodeAt.fetch_at hc 22 w.q rfl u (by rw [pu]; rfl)).trans w.qdec
  have hs : ordinaryStep u (.base (.BEQ .x8 .x6 w.qoff)) = some (u.setPC (if u.getReg .x8 == u.getReg .x6 then
      u.pc + signExtend13 w.qoff else u.pc + 4#64)) := by
    by_cases c : (u.getReg .x8 == u.getReg .x6) = true <;>
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,c]
  have g : RegsPreserved [.x6] s t := SymState.regsPreserved rfl s _
  refine ⟨t,run.trans (Steps.step hf hs (Steps.refl _)),?_,g,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change (if s.getReg .x8 == 1#64 then u.pc + signExtend13 w.qoff else u.pc + 4#64) = _
  rw [pu]
  have hi := h.bounds.high
  have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
    rw [h.here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  by_cases one : i = 1
  · rw [if_pos one,if_pos (by simp [eq,one])]
  · rw [if_neg one,if_neg (by simp [eq,one]),BitVec.add_assoc]
    rfl

/-- Yukon K5b: the queue glue's taken `beq` (at `pc+88`) lands on `target` (Yukon F1: through `w.qoff`). -/
def MatchJumpK (pc target : Word) (w : KWords) :=
  pc+88+signExtend13 w.qoff = target

theorem Arranged.match_jumpK {target : Word} (hc : CodeAt im pc (queueCodeK w))
    (jump : MatchJumpK pc target w) (hp : s.pc = pc+84)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 2 2 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchK hc hp
  rw [if_pos rfl] at pu
  exact ⟨u,run,gu,mu,hu.root (pu.trans jump) (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interiorK (hc : CodeAt im pc (queueCodeK w)) (lb : CodeAt im (pc+1104) leftBodyK) (hp : s.pc = pc+84)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (2+(40*b.2.2.length+1)) (2+(55*b.2.2.length+1)) t ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchK hc hp
  rw [if_neg (by omega)] at pu
  have link : CodeAt im (pc+92) batchBuildCodeK :=
    CodeAt.sub hc 23 18 (by change _ ≤ 41; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := hu.buildK link (by rw [bvK1 pc (show (92:Word)+1012 = 1104 from rfl)]; exact lb) pu wf
  rw [BitVec.add_assoc] at pt
  exact ⟨_,run.trans build,pt,gu.trans gt (by decide) (fun _ h => h),
    fun p out => (mt p out).trans (mu p),done⟩

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): `addi x6,x0,412; bgeu x8,x6,upCodeK`; `leave` is unused. -/
def childQueueCodeK (_leave : BitVec 32) (root : KWords) :=
  childCode ++ [0x19c00313#32,0x38647063#32] ++ queueCodeK root

shrincs_block tipReturnK := symRun {} [0x19c00313#32,0x38647063#32] 0x1000#64 2

theorem child_queue_linkK (hc : CodeAt im pc (childQueueCodeK leave w)) :
    CodeAt im pc childCode ∧ CodeAt im (pc+800) (queueCodeK w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 198 (by change _ ≤ 241; decide)
  · exact CodeAt.sub hc 200 41 (by change _ ≤ 241; decide)

theorem child_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+792)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+800 else pc+1692) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipReturnK rfl (CodeAt.sub hc 198 2 (by change _ ≤ 241; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 4996#64 else 4104#64) + (pc+792-4096#64) = _
  have lt : (!(s.getReg .x8).ult 412#64) = true ↔ ¬ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 792 4104 800 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 792 4996 1692 rfl

theorem join_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+708)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+800 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatch (child_queue_linkK hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_routeK hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_runK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+3 ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := arr.interiorK hc (by have h := sa.left; rwa [bvK1 pc (show (984:Word)+120 = 1104 from rfl)] at h) pu il wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem Filled.queue_taggedK (hc : CodeAt im pc (childQueueCodeK leave w)) (sa : OrderAtK im w (pc+800+984)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+7 ∧
      t.pc = pc+964 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_routeK hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_runK (a := a) (b := b) (child_queue_linkK hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
      ((gu _ (by decide)).trans post.ctx.base) ru (left.same mu) (right.same mu)
      (child_separation il hi fit) lc rc wf
  rw [BitVec.add_assoc] at pt
  have mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t :=
    fun p out => (mt p out).trans (mu p)
  have same := done.bounds.preserved mem
  have room := parent_space il hi rows.2.2.1
  have low := done.bounds.first
  have len := post.slab.len
  refine ⟨t,_,_,go.trans run,by omega,by omega,pt,gu.trans gt (by decide) (fun _ h => h),
    mem,⟨⟨tl,tr,done⟩,post.slab.below low (by omega) same,
    h.fresh.move (fun p _ h => same p (by omega) (by omega)),room,?_⟩,done⟩
  exact (same 0x1008 (by decide) (by omega)).trans post.ctx.tree

theorem root_from_childrenK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (jump : MatchJumpK pc (base+504) w) (shape : htShape 3 = .join m n l r)
    (id : s.getReg .x8 = 1) (tbl : s.getReg .x18 = 0x40000)
    (desc : d3.top.Descriptors s ys) (data : PairData sp orig s l r a.1 b.1)
    (ca : Completed s 2 A a) (cb : Completed s 3 B b) :
    ∃ t k, Steps im s k k t ∧ k ≤ arrangeBill 1 m+3 ∧
      PairData sp orig t l r a.1 b.1 ∧
      Top.RootInputAt (base+504) d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨tl,wl⟩ := ca.waiting
  obtain ⟨tr,wr⟩ := cb.waiting
  have left := wl.retag (root_data data.left (by decide))
  have right := wr.retag (root_data data.right (by decide))
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ desc.1
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := by
    have fit : a.1.es.length ≤ 2*d3.capacity 2 := ca.fit
    have eq : d3.entry 3 = d3.entry 2+48*d3.capacity 2 :=
      slab_next (i := 2) (by decide) (by decide)
    omega
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := arr.match_jumpK hc jump pu
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

def indexedCodeK (leave : BitVec 32) (root : KWords) := childQueueCodeK leave root ++ tablesCode

theorem indexed_linkK (hc : CodeAt im pc (indexedCodeK leave w)) :
    CodeAt im pc (childQueueCodeK leave w) ∧ CodeAt im (pc+964) tablesCode :=
  Survive.Fold91.split_code hc

theorem Filled.index_taggedK (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im w (pc+800+984)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1120 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_linkK hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_taggedK child sa hp il rows fit lc rc wf left right
  have eq := q.bounds.preserved mu
  have lo := q.bounds.first
  have cntL : countAt u (stateAddr (2*i)) = a.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact left.count
  have cntR : countAt u (stateAddr (2*i+1)) = b.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact right.count
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  obtain ⟨step,post⟩ := h.post
  obtain ⟨t,run,pt,gt,mt,done⟩ := marks.tables table pu cntL cntR bound
    (by have := left.room; omega) (by have := right.room; omega) (post.pairs.mono smallL smallR)
  rw [BitVec.add_assoc] at pt
  exact ⟨t,_,_,first.trans run,by omega,by omega,pt,
    gu.trans gt (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun p out => (mt p (fun _ h => out _ (List.mem_append_right _ h))).trans
      (mu p (fun _ h => out _ (List.mem_append_left _ h))),done,q.after_tables gt mt⟩

def joinedCodeK (leave : BitVec 32) (root : KWords) := indexedCodeK leave root ++ useCodeK

theorem joined_linkK (hc : CodeAt im pc (joinedCodeK leave w)) :
    CodeAt im pc (indexedCodeK leave w) ∧ CodeAt im (pc+1120) useCodeK :=
  Survive.Fold91.split_code hc

theorem Filled.readyK (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im w (pc+800+984)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1120 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_taggedK hc sa hp il rows fit smallL smallR room wr
      (left.from_batch ba post.keep.ldata) (right.from_batch bb post.keep.rdata)
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  refine ⟨t,n,c,run,le,price,pt,(gt _ (by decide)).trans (post.keep.regs _ (by decide)),mem,
    ⟨index,il,bound,by have := left.room; omega,by have := right.room; omega,loc.join.2.1,
      ?_,fun j hj => node_at wl hj⟩,queued⟩
  have frame := post.keep.inputs il hi
  have hdr : orig.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
    rows.2.2.2.2.2.2.1 (by omega)
  have := loc.1
  have := loc.2.1
  have := queued.bounds.first
  have := queued.bounds.sep
  have := queued.bounds.above
  have := Setup.top_bounds.1
  unfold W at hdr ⊢
  rw [mem,frame.row i (by change i < 824; omega) 16 (by decide) (by decide),hdr]
  · simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  · rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [arrangeWrites,pairWrites,tableArea,stateAddr,headPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem join_child_countedK {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeK leave w)) (sa : OrderAtK im w (pc+800+984))
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBillK i m cap es.length st a b) fun t z _ calls =>
        calls+es.length ≤ 2*cap ∧ (∃ out, z.1 = .join out a.1 b.1 st pairs) ∧
        t.pc = pc+1692 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  obtain ⟨indexed,scan⟩ := joined_linkK hc
  have pre := child_completion (child_queue_linkK (indexed_linkK indexed).1).1
  have more := join_from_children pre il loc wl wr hp id cur index total left right
    ca cb queues even rows slab mi
  unfold joinBody joinBillK
  refine Amt.bind more (by omega) ?_
  rintro v F cost calls price ⟨pv,len,filled⟩
  obtain ⟨u,n,c,sort,le,fee,pu,stack,mem,d,data⟩ :=
    filled.readyK indexed sa pv il rows loc ca.fit ca.upper cb.upper room wl wr ba bb
  obtain ⟨_,post⟩ := filled.post
  obtain ⟨_,wait⟩ := filled.right
  have run := use_run_countedK scan (by have h := sa.left; rw [bvK1 pc (show (800:Word)+984 = 1784 from rfl), bvK1 pc (show (1784:Word)+120 = 1904 from rfl)] at h; rw [bvK1 pc (show (1120:Word)+784 = 1904 from rfl)]; exact h) pu d ys wait.indices.1
  have bill := d.slab.len
  unfold rowsBillK at run
  unfold tableBill at fee
  refine (Amt.steps (k1 := c) (K := (20+(3+73*a.2.2.length+36*F.length+74*cap+5)))
    sort le le_rfl ?_).mono (by omega) (fun _ _ _ _ _ z => z)
  refine Amt.bind run le_rfl ?_
  rintro t ⟨out,J⟩ used hashes bound ⟨paid,pt,res⟩
  have writes := join_writes d filled.pre.length_le ca.upper cb.upper post.keep.mem mem res.mem
  have size : d3.capacity i = cap := rows.2.2.1
  obtain ⟨desc',batch⟩ := res.batch (st := st) (pairs := pairs) d data size desc ba bb cb.fit writes
  exact Amt.pure ⟨by omega,⟨out,rfl⟩,pt.trans (BitVec.add_assoc ..),res.stack.trans stack,res.here,desc',res.full,
    res.completed data.bounds.high size bill filled.pre rfl,batch,writes⟩

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen ascent without the two `lui x18,0x40` (x18 already holds the
node table base wherever it is read) and with the default prefix counts set before the parent test (a small
parent overwrites them with the loads). Words: root test (2), parity (2), parent block (5: `srli`, the two
defaults, `addi x6,x0,206`, `bgeu`), pointers (2), loads (2), sum (4), restore (2), sibling (2), root (2). -/
def upCodeK : List (BitVec 32) :=
  [0x00300313,0x04640863,0x00147313,0x04030063,0x00145413,0x00500193,0x00500213,0x0ce00313,0x00647a63,0x00741313,0x01230333,0x01c36183,0x05c36203,0x00418ab3,0x00f70e37,0x00341313,0x01c30333,0x00033d03,0x91dff06f,0x00140413,0x8ddff06f,0x00100413,0xc2dff06f]

/-- Yukon K5b: the order subroutine sits at the end of the schedule, after the ascent. -/
def scheduleK (root : KWords) := downCode ++ joinedCodeK 0x4fc0006f root ++ upCodeK ++ orderCodeK root ++ leftBodyK

proof_archive 507 "hY89TsQwEEb7nGLKREQrB4XARqIAJJqUHGCV2BPF4PVEjrM/nIBbbAlcKyfBxiCRpYhLz/feN2M7JINbGHiHYlS4UVK/VBB3HEp4IIF3FuQWeg7xb6SCfZJAGYF7s4SgvfYfML29/5nEPb8oWALxM0mNwg8qYIe85YyxonU2D5zpPJRdX10mMPaB+C/NbvLcackINCETVOexdeFiClt7T+JYQXkLzdHVUWNrqWE6fbyioVQ10+nTD59Gs5M7XD2SEutsNfRK2g33d3V8hrXSDDZ19YugL5ihA3LSIh37RfS7ZMbW6fKmwe8wPNTc/lCuzm8bLo2iLw=="
shrincs_block upRootTestK := symRun {} (upCodeK.take 2) 4096#64 2

shrincs_block upParityK := symRun {} ((upCodeK.drop 2).take 2) 4096#64 2

shrincs_block upSiblingK := symRun {} ((upCodeK.drop 19).take 2) 4096#64 2

shrincs_block upRootK := symRun {} (upCodeK.drop 21) 4096#64 2

theorem up_testK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+84 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc upRootTestK rfl link s hp trivial,?_,id,rfl,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4180#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 84
  · exact bv_reloc_pc0 pc 8

theorem up_test_sideK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+76 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_testK hc hp id hi
  rw [if_neg ne] at pv
  refine ⟨_,run.trans (symRun_reloc upParityK rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,xv,sv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4164#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4164 76 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_runK (hc : CodeAt im (pc+1752) upCodeK) (hp : s.pc = pc+1752)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,_,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSiblingK rfl (CodeAt.sub hc 19 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1752 _]
    exact bv_reloc_off pc 1828 2272 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

theorem root_runK (hc : CodeAt im (pc+1752) upCodeK) (hp : s.pc = pc+1752)
    (id : s.getReg .x8 = W 3) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+860 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,xv,sv,mv⟩ := up_testK hc hp id (by decide)
  rw [if_pos rfl] at pv
  refine ⟨_,run.trans (symRun_reloc upRootK rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,rfl,xv.trans tbl,sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 1752 _]
  exact bv_reloc_off pc 1836 3120 860 rfl

shrincs_block upParentK := symRun {} ((upCodeK.drop 4).take 5) 4096#64 5

shrincs_block upPtrsK := symRun {} ((upCodeK.drop 9).take 2) 4096#64 2

shrincs_block upReadK := symRun {} ((upCodeK.drop 11).take 2) 4096#64 2

shrincs_block upSumK := symRun {} ((upCodeK.drop 13).take 4) 4096#64 4

shrincs_block upRestoreK := symRun {} ((upCodeK.drop 17).take 2) 4096#64 2

/-- Yukon K5b: `srli`, the two defaults, `addi x6,x0,206`, `bgeu`; x18 is carried through. -/
theorem parent_runK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if i < 206 then pc+36 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x3 = W 5 ∧ t.getReg .x4 = W 5 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_,run.trans (symRun_reloc upParentK rfl (CodeAt.sub hc 4 5 (by decide)) v pv trivial),
    ?_,shift,xv,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4116#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4116 36 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

/-- Yukon K5b: a small parent loads both prefix counts (4 steps); a large one keeps the defaults. -/
theorem read_bothK (hc : CodeAt im pc upCodeK)
    (hp : s.pc = if i < 206 then pc+36 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : i < 206 → s.getReg .x18 = 0x40000) (d3 : s.getReg .x3 = W 5) (d4 : s.getReg .x4 = W 5)
    (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 4 ∧ t.pc = pc+52 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrsK rfl (CodeAt.sub hc 9 2 (by decide)) s hp trivial
    let v := upPtrsK.res.st.toState s (upPtrsK.res.pc.eval s + (pc+36-4096#64))
    have pv : v.pc = pc+44 := bv_reloc_off pc 36 4104 44 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id (tbl small)
    have next := symRun_reloc upReadK rfl (CodeAt.sub hc 11 2 (by decide)) v pv (by
      simp only [Result.obligs,upReadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,le_rfl,bv_reloc_off pc 44 4104 52 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨s,0,Steps.refl _,by decide,hp,id,d3,d4,rfl,fun _ => rfl⟩

theorem ascend_runK (hc : CodeAt im (pc+1752) upCodeK) (hp : s.pc = pc+1752)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (tbl : i < 206 → s.getReg .x18 = 0x40000)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,xv,v3,v4,sv,mv⟩ := parent_runK hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_bothK hc pv iv (fun h => xv.trans (tbl h)) v3 v4 hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSumK rfl (CodeAt.sub hc 13 4 (by decide)) u pu trivial
  let z := upSumK.res.st.toState u (upSumK.res.pc.eval u + (pc+1752+52-4096#64))
  have pz : z.pc = pc+1752+68 := bv_reloc_off (pc+1752) 52 4112 68 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestoreK rfl (CodeAt.sub hc 17 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestoreK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 9+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1752 _]
    exact bv_reloc_off pc 1820 2336 60 rfl
  · simp only [SymState.toState_getReg,upRestoreK.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)


/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the tip glue's `bgeu` goes straight to the ascent. -/
theorem tip_leaveK (hc : CodeAt im pc (joinedCodeK 0x4fc0006f w))
    (hp : s.pc = pc+792) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+1692 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_routeK (indexed_linkK (joined_linkK hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  exact ⟨v,run,pv,(gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

structure VisitedK (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+1752
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1
  /-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): a join's visit ends with the node table base in x18. -/
  base : i < 412 → t.getReg .x18 = 0x40000

def VisitK (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      VisitedK pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_visitK (hc : CodeAt im pc (scheduleK w)) (cap : Nat) : VisitK im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).1
    have run := tip_child child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(34+62*(5-es.length)+3)) _ (tip_price size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leaveK code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 2 ≤ 34+62*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 2) (K := 0) leave le_rfl le_rfl (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good,fun h => absurd h (by omega)⟩,number.le⟩

theorem join_returnK (hc : CodeAt im pc (scheduleK w)) (sa : OrderAtK im w (pc+60+800+984)) (il : 2 ≤ i)
    (loc : Located 3 (.join m cap l r) i k x) (hd : d3.top.Descriptors orig ys)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x) (room : Room (.join m cap l r))
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (pd : Pd (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top orig (.join m cap l r) i (.join es L R st pairs))
    (saved : orig.getMem (W (checkpoint i)) = W st)
    (left : Foot (2*i) L.es.length orig s) (ready : ReadyChild s (2*i) l L a)
    (wa : Wf l a.1) (right : VisitedK pc s u (2*i+1) r R b) :
    Amt im u (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (19+joinBillK i m cap es.length st a b) fun t z _ calls =>
        (Wf (.join m cap l r) z.1 → VisitedK pc orig t i (.join m cap l r) (.join es L R st pairs) z) ∧
        calls+es.length ≤ 2*cap := by
  obtain ⟨_,code,upCodeK,_⟩ := schedule_linkK hc
  have hi : i < 412 := rows.2.1
  have span := span_of il (by omega)
  obtain ⟨keep,save,le,re⟩ := child_frames il hi
    (lazy_size rows.2.2.2.2.2.2.2.1 ev.2.2.2.1) (lazy_size rows.2.2.2.2.2.2.2.2 ev.2.2.2.2) left right.foot
  have cu := ready.afterRight (by omega) hi (right.foot.rows.descriptors (left.rows.descriptors hd)) right.foot
  obtain ⟨v,n,run,cost,pv,iv,idx,total,lft,rgt,sp,mv⟩ :=
    ascend_runK upCodeK right.exit right.id il hi (fun h => right.base (by omega)) (save.trans saved) cu.full
      right.ready.full
  have pre : Foot i es.length orig v :=
    ((left.up (e := 0) (by omega) (by decide)).trans
      (right.foot.up (by omega) (by decide))).trans (Foot.same sp mv)
  have desc := pre.rows.descriptors hd
  have input := parent_input il rows ev wf rest desc (keep.trans fun _ _ _ => mv _)
    (eqr_chain le (fun _ _ _ => mv _)) (eqr_chain re (fun _ _ _ => mv _))
  have ca := cu.move (span_of (by omega) (by omega)) desc (intact_same mv)
  have cb := right.ready.move (span_of (by omega) (by omega)) desc (intact_same mv)
  apply Amt.steps run cost cost
  refine (join_child_countedK code sa il loc wa right.wf pv iv input.cursor idx total lft rgt ca.done cb.done
    input.children ⟨ev.2.1,ev.2.2.1⟩ (pre.rows.rows rows) input.slab pd.1 desc room ca.batch cb.batch).mono le_rfl ?_
  rintro t z _ _ _ ⟨paid,⟨out,eq⟩,pt,stack,here,_,full,done,batch,mem⟩
  have foot := Foot.join span hi ev.1 rows.2.2.1 rows.2.2.2.1 ca.done.fit cb.done.fit stack mem
  refine ⟨fun good => ⟨pt.trans (BitVec.add_assoc ..),here.id,pre.trans foot,
    ⟨?_,done,?_,batch⟩,good,fun _ => here.base⟩,paid⟩
  · rw [prefixCount,if_pos hi]; exact full
  · have size : z.1.es.length ≤ slots i := done.fit
    rw [eq] at size ⊢
    exact ⟨size,ca.sized,cb.sized⟩

theorem join_visitK (hc : CodeAt im pc (scheduleK w)) (sa : OrderAtK im w (pc+60+800+984)) (vl : VisitK im pc l) (vr : VisitK im pc r) :
    VisitK im pc (.join m cap l r) := by
  intro s ys S i k x hp id il loc hd rows room ev wf pd rest
  cases S with
  | tip => exact ev.elim
  | join es L R st pairs =>
    have hi : i < 412 := rows.2.1
    have span := span_of il (by omega)
    have even : L.es.length = (st+1)/2 ∧ R.es.length = st/2 := ⟨ev.2.1,ev.2.2.1⟩
    obtain ⟨down,_,upCodeK,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,stack,saved,mem⟩ := descend_run (st := st) down hp id hi (by
      rw [restored_count rest.2.2.2.2.1,restored_count rest.2.2.2.2.2]; omega)
    have f := Foot.store span (lazy_size rows ev) stack mem
    have desc := f.rows.descriptors hd
    have rs := f.rows.rows rows
    have data := (descend_intact span mem).restore il rows rest ev wf
    have rl := rs.2.2.2.2.2.2.2.1
    have rr := rs.2.2.2.2.2.2.2.2
    have price := join_room ev
    suffices h : Amt im s (batchP (htCtx 3 0 ys) (.join m cap l r) k x (.join es L R st pairs))
        (traverseBill (.join m cap l r) (.join es L R st pairs)) (fun t z _ calls =>
          (Wf (.join m cap l r) z.1 → VisitedK pc s t i (.join m cap l r) (.join es L R st pairs) z) ∧
          calls + tot (.join es L R st pairs) ≤ (Tr.join m cap l r).hardAt) by
      exact (Wk.Amt.inv h (batch_wf _ (fun _ _ _ => rfl) _ k x _ wf)).mono le_rfl
        (fun _ _ _ _ _ p => ⟨p.1.1 p.2.1,p.1.2⟩)
    rw [batchP_join]
    let bill := traverseBill (.join m cap l r) (.join es L R st pairs)
    apply Amt.mono (K := 14+(bill-14)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps start le_rfl le_rfl
    refine Amt.bind (vl pv iv (by omega) loc.join.2.2.1 desc rl room.2.1 ev.2.2.2.1 wf.2.2.1
      pd.2.1 data.2.2.2.2.1) (by unfold bill; omega) ?_
    rintro t a ka na ka' ⟨left,paid⟩
    obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK upCodeK left.exit left.id hi
    have fl := left.foot.trans (Foot.same su mu)
    have du := fl.rows.descriptors desc
    have ra := left.ready.move (span_of (by omega) (by omega)) du (intact_same mu)
    have safe := fl.other (k := 2*i+1) (fun _ p q => Sub.neZ (by omega) p q)
    have init := safe.restore (by omega) rr data.2.2.2.2.2 ev.2.2.2.2 wf.2.2.2
    apply Amt.mono (K := 6+(bill-14-ka-6)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps go le_rfl le_rfl
    refine Amt.bind (vr pu iu (by omega) loc.join.2.2.2 du (fl.rows.rows rr) room.2.2
      ev.2.2.2.2 wf.2.2.2 pd.2.2 init) (by unfold bill; omega) ?_
    rintro y b kb nb kb' ⟨right,paid'⟩
    have ca := ra.afterRight (by omega) hi (right.foot.rows.descriptors du) right.foot
    have total := join_priceK il hi rows.2.2.2.1 rl.cap rr.cap ca.done right.ready.done ev
    refine (join_returnK hc sa il loc desc rs room ev wf pd data saved fl ra left.wf right).mono
      (by unfold bill; omega) ?_
    rintro z c _ _ _ ⟨endAt,count⟩
    refine ⟨fun good => ?_,by simp only [tot,Tr.hardAt]; omega⟩
    have finish := endAt good
    exact { finish with foot := f.trans finish.foot }

theorem visitK (hc : CodeAt im pc (scheduleK w)) (sa : OrderAtK im w (pc+60+800+984)) (l : Tr) : VisitK im pc l := by
  induction l with
  | tip cap => exact tip_visitK hc cap
  | join _ _ _ _ vl vr => exact join_visitK hc sa vl vr

theorem schedule_runsK (hc : CodeAt im pc (scheduleK w)) (sort : CodeAt im (sortSiteK w (pc+1844)) CODE_sort)
    (jump : MatchJumpK (pc+860) (base+504) w) :
    Runs im base pc sp := by
  intro s ys m n l r L R shape hp stack hd el er wl wr pl pr dl dr
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ hd.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  obtain ⟨lcost,rcost⟩ := root_price shape el er rl.cap rr.cap
  obtain ⟨down,code,upCodeK,order,lb⟩ := schedule_linkK hc
  have sa : OrderAtK im w (pc+60+800+984) :=
    ⟨by rw [BitVec.add_assoc,BitVec.add_assoc]; exact order,by rw [BitVec.add_assoc,BitVec.add_assoc]; exact sort,
      by rw [bvK1 pc (show (60:Word)+800 = 860 from rfl),bvK1 pc (show (860:Word)+984 = 1844 from rfl),
        bvK1 pc (show (1844:Word)+120 = 1964 from rfl)]; exact lb⟩
  refine ⟨0xf52000,fun t a => VisitedK pc s t 2 l L a,?_,?_⟩
  · obtain ⟨v,start,pv,iv,sv,mv⟩ := schedule_start down hp
    have f : Foot 2 L.es.length s v := Foot.same sv mv
    apply Amt.mono _ lcost (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    refine (visitK hc sa l pv iv (by decide) loc.join.2.2.1 (f.rows.descriptors hd) (f.rows.rows rl)
      lc el wl pl ((intact_same mv).restore (by decide) rl dl el wl)).mono le_rfl ?_
    rintro t a _ _ _ ⟨left,paid⟩
    exact ⟨{left with foot := f.trans left.foot},paid⟩
  intro t a left _ _ _
  obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK (i := 1) upCodeK left.exit left.id (by decide)
  have f := left.foot.trans (Foot.same su mu)
  have du := f.rows.descriptors hd
  have ra := left.ready.move (span_of (by decide) (by decide)) du (intact_same mu)
  have safe := f.other (k := 3) (fun _ p q => Sub.neZ (i := 1) (by decide) p q)
  have init := safe.restore (by decide) rr dr er wr
  have h := visitK hc sa r pu iu (by decide) loc.join.2.2.2 du (f.rows.rows rr) rc er wr pr init
  apply Amt.mono _ rcost (fun _ _ _ _ _ p => p)
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind h (Nat.le_add_right ..) ?_
  rintro y b kb nb kb' ⟨right,paid⟩
  obtain ⟨v,ret,pv,iv,tbl,sv,mv⟩ := root_runK upCodeK right.exit right.id (right.base (by decide))
  have g := right.foot.trans (Foot.same sv mv)
  have dv := g.rows.descriptors du
  have ca := ReadyChild.afterRight (i := 1) ra (by decide) (by decide) dv g
  have cb := right.ready.move (span_of (by decide) (by decide)) dv (intact_same mv)
  have data : PairData sp s v l r a.1 b.1 := by
    refine ⟨g.stack.trans (f.stack.trans stack),fun p out => (g.out p out).trans (f.out p out),
      ca.batch,cb.batch,?_⟩
    have fit : b.1.es.length ≤ slots 3 := cb.done.fit
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 fit) _)
      (slot_before (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide))
  have queue := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).2
  rw [BitVec.add_assoc] at queue
  obtain ⟨z,k,run,price,res,input⟩ := root_from_childrenK queue (by rw [← BitVec.add_assoc]; exact sa) pv jump shape iv tbl dv data ca.done cb.done
  refine (Amt.steps (k1 := 4) (K := arrangeBill 1 m+3) ret le_rfl le_rfl ?_).mono
    (by omega) (fun _ _ _ _ _ p => p)
  exact Amt.steps (K := 0) run price price (Amt.pure ⟨res,input,paid⟩)

end F1ScheduleK


section F1Signer

/-- Wave 5A F1 (adapted from ded58e22 onto S = 2,753): signer's scheduleK copy at 0x39cc,
    with qoff = (0x3488+504) - (0x39cc+860+88) = -1788 (6404#13) and
    soff = 0x3560 - (0x39cc+1844+52) = -3024 (2094128#21). -/
def kwSign : KWords := ⟨0x906400e3#32, 6400#13, rfl, 0xc2cff0ef#32, 2094124#21, rfl⟩

theorem scheduleK_length (w : KWords) : (scheduleK w).length = 513 := rfl

theorem signer_runsK {im : Image} {sp : Nat} (hc : CodeAt im 0x39cc (scheduleK kwSign))
    (sort : CodeAt im 0x3560 CODE_sort) : Runs im 0x3488 0x39cc sp :=
  schedule_runsK (w := kwSign) hc
    (by rw [show sortSiteK kwSign (0x39cc+1844) = 0x3560 from by decide]; exact sort)
    (show (0x39cc+860:Word)+88+signExtend13 kwSign.qoff = 0x3488+504 by decide)

end F1Signer

end Sr.TopE.Select.Fallback
end ShrincsGolfCandidate.S2769.Machine
