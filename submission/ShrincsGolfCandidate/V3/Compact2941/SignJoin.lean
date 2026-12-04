import ShrincsGolfCandidate.V3.Compact2941.SignClose
import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Compact2941.SignRole
import ShrincsGolfCandidate.V3.Compact2941.SignEntry

namespace ShrincsGolfCandidate.V3.Compact2941.SignJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
set_option maxRecDepth 8192
attribute [local irreducible] Selective2940.reduceWire Spec.encodeSig

def Saved : Prop := ∀ (s : MachineState) (sig : Spec.Sig), s.pc = 0x21f0 →
    SignTailRefinement.TailFields s sig → SignRefinement.SignatureNodes s sig →
    ∃ k cy t, k ≤ 1010 ∧ cy ≤ 2020 ∧ Steps SignImage.image s k cy t ∧
      SignClose.outputAt (fun u => readBuffer u 128 2939) 0x1298 t (Selective2940.reduceWire (Spec.encodeSig sig))


private def Done (s : MachineState) (v : Option Selective2940.Public) : Prop :=
  SignOldExit.expected s ∧ ∃ k cy t, k≤1012 ∧ cy≤2022 ∧ Steps SignImage.image s k cy t ∧ SignExit.terminal t v

private theorem packed_exit (s t : MachineState) (k cy : Nat) (v : Option Selective2940.Public)
    (pc : s.pc=0x21f0) (nk : k≤1010) (ny : cy≤2020) (go : Steps SignImage.image s k cy t)
    (atPc : match v with | some b => t.pc=0x1298 ∧ readBuffer t 128 2939=b | none => t.pc=0x12a4) :
    Done s v := by
  refine ⟨Or.inl pc,?_⟩
  cases v with
  | none =>
    obtain ⟨u,rest,halt⟩ := SignExit.refuse t atPc
    exact ⟨k+2,cy+2,u,by omega,by omega,go.trans rest,halt⟩
  | some b =>
    obtain ⟨hp,hb⟩ := atPc
    obtain ⟨u,rest,halt⟩ := SignExit.give t hp
    rw [hb] at halt
    exact ⟨k+2,cy+2,u,by omega,by omega,go.trans rest,halt⟩

private def Inputs (s : MachineState) (w : Spec.Sig) : Prop :=
  s.pc = 0x21f0 ∧ SignRefinement.SignatureNodes s w ∧ SignTailRefinement.TailFields s w

private def PackedAt (t : MachineState) (v : Option Selective2940.Public) : Prop :=
  SignClose.outputAt (fun u => readBuffer u 128 2939) 0x1298 t v

private theorem given_packed (s : MachineState) (v : Option Selective2940.Public) (pc : s.pc=0x21f0)
    (out : ∃ k cy t, k≤1010 ∧ cy≤2020 ∧ Steps SignImage.image s k cy t ∧ PackedAt t v) : Done s v := by
  obtain ⟨k,cy,t,nk,ny,go,h⟩ := out
  apply packed_exit s t k cy v pc nk ny go
  cases v <;> exact h

private def ForOption {T : Type} (absent : Prop) (present : T → Prop) : Option T → Prop
  | none => absent
  | some w => present w

private theorem suffix_any {T : Type} (f : T → Option Selective2940.Public) (p : T → Prop)
    (s : MachineState) (save : ∀ w, p w → Done s (f w)) (v : Option T)
    (condition : ForOption (s.pc=0x1170 ∨ s.pc=0x1e54) p v) :
    Done s (v.bind f) := by
  cases v with
  | none =>
    obtain ⟨t,go,halt⟩ := SignExit.old_failure s condition
    exact ⟨Or.inr condition,3,3,t,by decide,by decide,go,halt⟩
  | some w => exact save w condition

private theorem suffix_some (saved : Saved) (s : MachineState) (w : Spec.Sig) (i : Inputs s w) :
    Done s (Selective2940.reduceWire (Spec.encodeSig w)) := by
  exact given_packed s _ i.1 (saved s w i.1 i.2.2 i.2.1)

theorem sign (saved : Saved) (h : Hash) (sk : SecretKey) (msg : Message) : SignRole.Good h sk msg := by
  obtain ⟨s,c,path,room,cycles,comp,calls,actual⟩ := SignEntry.reached h sk msg
  have converted : ForOption (s.pc=0x1170 ∨ s.pc=0x1e54) (Inputs s) (Spec.v3SignStructF h sk msg) := by
    generalize hx : Spec.v3SignStructF h sk msg = x at actual ⊢
    cases x <;> exact actual
  obtain ⟨pc,k,cy,t,nk,ny,go,halt⟩ :=
    suffix_any (fun w => Selective2940.reduceWire (Spec.encodeSig w)) (Inputs s) s (suffix_some saved s)
      (Spec.v3SignStructF h sk msg) converted
  exact SignRole.of_trace path pc (by omega) (by omega) (by omega) comp calls go halt

end ShrincsGolfCandidate.V3.Compact2941.SignJoin
