import ShrincsGolfCandidate.V3.Compact2943.VerifyTailLoader
import ShrincsGolfCandidate.V3.Compact2943.VerifyTailAux
import ShrincsGolfCandidate.V3.Compact2943.VerifyBlocks
import ShrincsGolfCandidate.V3.SignCommon
namespace ShrincsGolfCandidate.V3.Compact2943.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure StoreInputs (m : Message) (pk : PublicKey) (b : Wire.Short) (j : Nat) (s : MachineState) : Prop where
  x8 : s.getReg .x8=tailWord b 0
  x9 : s.getReg .x9=tailWord b 1
  x18 : s.getReg .x18=tailWord b 2
  x19 : s.getReg .x19=tailWord b 3
  x20 : s.getReg .x20=BitVec.ofNat 64 (Counters.decode (Wire.compactView b).counters).c0
  x21 : s.getReg .x21=BitVec.ofNat 64 (Counters.decode (Wire.compactView b).counters).c1
  x22 : s.getReg .x22=BitVec.ofNat 64 (Counters.decode (Wire.compactView b).counters).c2
  x23 : s.getReg .x23=BitVec.ofNat 64 (Counters.decode (Wire.compactView b).counters).c3
  x24 : s.getReg .x24=BitVec.ofNat 64 (8*(Wire.compactView b).group.toNat)
  x25 : s.getReg .x25=BitVec.ofNat 64 j
  regs : ∀ r : Reg, r ∈ [.x1,.x2,.x3,.x4,.x15,.x16,.x17] → s.getReg r=(loaded m pk b).getReg r
  mem : ∀ a, ¬scratch a → s.getMem a=(loaded m pk b).getMem a
  aux : Aux (loaded m pk b) s

private theorem aux_of_core {s t : MachineState} (eq : core t=core s) : Aux s t := by
  constructor
  · have h := congrArg (fun u : MachineState => u.regs .x0) eq;exact h
  · have h := congrArg MachineState.code eq;exact h
  · have h := congrArg MachineState.committed eq;exact h
  · have h := congrArg MachineState.publicValues eq;exact h
  · have h := congrArg MachineState.privateInput eq;exact h
  · have h := congrArg MachineState.inputBufBase eq;exact h

theorem source_aux (m : Message) (pk : PublicKey) (b : Wire.Short) (r : Wire.Long) :
    Aux (initialState Images.submission .verify (m,pk,r)) (loaded m pk b) :=
  (congrArg₂ Aux (long_eq m pk r) (short_eq m pk b)).mpr
    (aux_of_core ((loader_core m pk b).trans (loader_core m pk r).symm))

theorem regs_match (m : Message) (pk : PublicKey) (b : Wire.Short) (r : Wire.Long) :
    (loaded m pk b).regs=(initialState Images.submission .verify (m,pk,r)).regs :=
  (congrArg MachineState.regs (short_eq m pk b)).trans ((loader_regs m pk b).trans
    ((loader_regs m pk r).symm.trans (congrArg MachineState.regs (long_eq m pk r)).symm))

theorem scratch_zero (s : MachineState) (a : Word) (h : scratch a) : (store.res.toState s).getMem a=0 := by
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> rfl

theorem scratch_ge (a : Word) (h : scratch a) : 8192≤a.toNat := by
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

private def writes (n : Nat) : Prop := n∈([3040,3048,3056,3064,8192,8200,8208,8216,8224,8232,8240,8248,8736,8744,8752,8760]:List Nat)
private instance : DecidablePred writes := fun _=>by unfold writes;infer_instance
theorem store_off (s : MachineState) (a : Word) (ht : ¬isTail a) (hs : ¬scratch a) :
    (store.res.toState s).getMem a=s.getMem a := by
  have no : ¬writes a.toNat := by
    intro h
    change a.toNat ∈ ([3040,3048,3056,3064]++[8192,8200,8208,8216,8224,8232,8240,8248,8736,8744,8752,8760] : List Nat) at h
    have e := List.mem_map_of_mem (f:=BitVec.ofNat 64) h
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,List.map_append,List.mem_append] at e
    exact e.elim ht hs
  have fr := SignCommon.Frame.of_constant_writes s store.res writes (by decide +kernel)
  have h:=fr a.toNat a.isLt no
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using h

end ShrincsGolfCandidate.V3.Compact2943.VerifyTail
