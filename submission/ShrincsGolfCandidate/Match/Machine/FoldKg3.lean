-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen code from 0x15ac moves -8 (the leaf at 0x1604, chain bases 0x160c/0x1608, headers at 0x16a0).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v3): keygen chains share one header per loop body; x21, x24 and x17 carry from chain to chain.
import ShrincsGolfCandidate.Match.Machine.FoldKg

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Image} {base : Word} {tab : Nat}

theorem plain3 : (row91 3).plain = 13 := rfl
theorem size3 : (row91 3).size = 22 := rfl

def fix3 (src lf : Nat) (s : MachineState) : MachineState :=
  (s.setReg .x21 (BitVec.ofNat 64 src)).setReg .x24
    ((BitVec.ofNat 64 (3 : Fin 4).val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))

structure GenAt3 (tab tree lf src dst : Nat) (x : S54F.Sends) (c : Nat) (v : S54F.Table)
    (s : MachineState) : Prop where
  gen : GenAtBase tab 3 tree lf src dst x c v (fix3 src lf s)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (src+24*c)
  x24 : s.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf c 0 0
  x31 : s.getReg .x31 = 0x10000000#64
  x17 : (row91 3).plain < c → s.getReg .x17 = pointerBase tab 3 (c-1) 0

theorem fix3_reg {src lf : Nat} {s : MachineState} {r : Reg} (h21 : r ≠ .x21) (h24 : r ≠ .x24) :
    (fix3 src lf s).getReg r = s.getReg r := by
  unfold fix3
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h24),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h21)]

theorem GenAtBase.congr3 {l : Fin 4} {tree lf src dst c : Nat} {x : S54F.Sends}
    {v : S54F.Table} {s t : MachineState} (g : GenAtBase tab l tree lf src dst x c v s)
    (hr : ∀ r, r ≠ .x4 → t.getReg r = s.getReg r) (m : ∀ a, t.getMem a = s.getMem a) :
    GenAtBase tab l tree lf src dst x c v t := by
  have node (a : Word) (y : Node) (h : NodeAt s a y) : NodeAt t a y := by
    unfold NodeAt at *
    rw [m,m,m]; exact h
  refine ⟨fun i hi => node _ _ (g.inputs i hi),?_,fun i hi => (m _).trans (g.zeros i hi),
    fun i hi => node _ _ (g.outs i hi),
    (hr _ (by decide)).trans g.x5,(hr _ (by decide)).trans g.x9,(hr _ (by decide)).trans g.x11,
    (hr _ (by decide)).trans g.x12,(hr _ (by decide)).trans g.x21,(hr _ (by decide)).trans g.x22,
    (hr _ (by decide)).trans g.x23,(hr _ (by decide)).trans g.x24,(hr _ (by decide)).trans g.x25,
    (hr _ (by decide)).trans g.x26,(hr _ (by decide)).trans g.x27⟩
  have h := g.bufs
  refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
    fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
  intro i hi
  have p := h.pairs i hi
  refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
  · intro a
    exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
  · intro a
    exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩

theorem bufs_mem {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (h : BuffersBase tab l tree c v s) (m : ∀ a, t.getMem a = s.getMem a) :
    BuffersBase tab l tree c v t := by
  refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
    fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
  intro i hi
  have p := h.pairs i hi
  refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
  · intro a
    exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
  · intro a
    exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩

theorem saved_mem {dst c : Nat} {r : S54F.Row} {u t u' t' : MachineState} {x : Node}
    (h : Saved dst r c u t x) (mu : ∀ a, u'.getMem a = u.getMem a)
    (mt : ∀ a, t'.getMem a = t.getMem a) : Saved dst r c u' t' x := by
  unfold Saved at *
  split
  next e =>
    rw [if_pos e] at h
    refine ⟨fun a h1 h2 h3 => (mt a).trans ((h.mem a h1 h2 h3).trans (mu a).symm),?_,?_⟩
    · have low := h.low
      unfold lowAt at low ⊢
      rw [mt,mt]; exact low
    · rw [mt,mu]; exact h.bits
  next e =>
    rw [if_neg e] at h
    refine ⟨fun a ha => (mt a).trans ((h.mem a ha).trans (mu a).symm),?_⟩
    have node := h.node
    unfold NodeAt at node ⊢
    rw [mt,mt,mt]; exact node

theorem hdr3_zero (lf : Nat) (hlo : lf < 1024) :
    (BitVec.ofNat 64 (3 : Fin 4).val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) =
      packHdr0 0 KIND_F_HT 3 lf 0 0 0 := by
  have h := packHdr0_fHt 3 lf 0 (by decide) (by omega) (by omega)
  rw [show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 from rfl,BitVec.or_zero] at h
  exact h

theorem hdr3_succ (lf c : Nat) (hc : c + 1 < 32) :
    packHdr0 0 KIND_F_HT 3 lf c 0 0 + 0x10000000#64 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 := by
  unfold packHdr0
  rw [show (0x10000000#64 : BitVec 64) = BitVec.ofNat 64 268435456 from rfl,bv_ofNat_add]
  refine congrArg _ ?_
  have h2 : c % 32 = c := Nat.mod_eq_of_lt (by omega)
  have h3 : (c+1) % 32 = c+1 := Nat.mod_eq_of_lt hc
  rw [h2,h3]
  omega

theorem GenAt3.start {tree lf src dst : Nat} {x : S54F.Sends} {s : MachineState} (hlo : lf < 1024)
    (g : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) : GenAt3 tab tree lf src dst x 0 (fun _ _ => 0) s := by
  refine ⟨g.congr3 ?_ (fun _ => rfl),by rw [g.x21]; rfl,by rw [g.x24,hdr3_zero lf hlo],x31,
    fun h => absurd h (by decide)⟩
  intro r _
  by_cases e21 : r = .x21
  · subst e21
    unfold fix3
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide),
      g.x21]
  by_cases e24 : r = .x24
  · subst e24
    unfold fix3
    rw [MachineState.getReg_setReg_eq (by decide),g.x24]
  exact fix3_reg e21 e24

def hdrHead (p : Bool) : List (BitVec 32) :=
  [0x000abe03#32,0x008abe83#32,0x010abf03#32,0x018a8a93#32,0x02a00813#32,0x000c0693#32,
   0x01fc0c33#32,if p then 0x000d0513#32 else 0x15488893#32]
def kgHdr (p : Bool) := hdrHead p ++ (loopCode p ++ kgRet)

def kgLeaf3 : Word := 0x1604#64
def kgTarget3 (p : Bool) : Word := if p then 0x180c#64 else 0x1878#64

def pre3 (c : Nat) : List (BitVec 32) := if c = 13 then [0xf54b8893#32] else []

def kgSkip3 : Nat → Nat
  | 0 => 0
  | c+1 => kgSkip3 c + ((pre3 c).length + 1 + (endCode (row91 3) c).length)

def kgSite3 (c : Nat) : Word :=
  kgLeaf3 + BitVec.ofNat 64 (4*kgSkip3 c) + BitVec.ofNat 64 (4*(pre3 c).length)
def kgDelta3 (c : Nat) := (kgTarget3 (plainAt 3 c) - kgSite3 c).toNat % 2^21
def kgCall3 (c : Nat) := jalX4 (kgDelta3 c)

def KgCallOK3 (c : Nat) : Prop :=
  isCallX4 (kgCall3 c) (BitVec.ofNat 21 (kgDelta3 c)) = true ∧
  kgSite3 c + signExtend21 (BitVec.ofNat 21 (kgDelta3 c)) = kgTarget3 (plainAt 3 c) ∧
  (kgSite3 c + 4#64) &&& ~~~1#64 = kgSite3 c + 4#64

instance (c : Nat) : Decidable (KgCallOK3 c) := by unfold KgCallOK3; infer_instance

section
set_option Elab.async false
set_option maxHeartbeats 850000

end

section
set_option Elab.async false
set_option maxHeartbeats 850000

end

structure KgHdrs (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget3 p) (kgHdr p)

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
