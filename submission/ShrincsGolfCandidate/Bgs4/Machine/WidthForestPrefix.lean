import ShrincsGolfCandidate.Bgs4.Machine.WidthForestSignFrame
import ShrincsGolfCandidate.Bgs4.Machine.SignProof
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestPrefix
open Codebook WidthForestRouted
open private bgsLayerMem bgsBuildOwnerMem bgsCurRange aligned_preserves_getByte from ShrincsGolfCandidate.Bgs4.Machine.SignProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base SigMem Images SignProof WidthRoute
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
abbrev Row := Fin BGS_R
def prior (gd : GoodDigest) (r : Nat) : List Bool :=
  ((List.finRange BGS_R).take (7-r)).flatMap (WidthFlags.ownerAt gd)

private theorem plen (f : Row → List Bool) (n : ∀ j,(f j).length=7) (xs : List Row) :
    (xs.flatMap f).length=xs.length*7 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,n,ih,List.length_cons,Nat.succ_mul];omega

theorem count (gd : GoodDigest) (j : Row) : (prior gd j.val).length=bgsLayerSigBase j.val := by
  rw [prior,plen _ (fun k => by simp [WidthFlags.ownerAt,WidthFlags.owner]),List.length_take,List.length_finRange]
  change min (7 - j.val) 8 * 7=(7-j.val)*7
  omega

private theorem grow (f : Row → List Bool) (n : Nat) (h : n<BGS_R) :
    (((List.finRange BGS_R).take (n+1)).flatMap f) =
    ((List.finRange BGS_R).take n).flatMap f ++ f ⟨n,h⟩ := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.flatMap_append,List.flatMap_singleton,List.getElem_finRange]
  simp

theorem last (gd : GoodDigest) : prior gd 0 ++ suffix ⟨0,by decide⟩ (gd.ranks ⟨0,by decide⟩) = WidthFlags.forest gd := by
  have g := grow (WidthFlags.ownerAt gd) 7 (by decide)
  have all : (List.finRange BGS_R).take (7+1) = List.finRange BGS_R :=
    List.take_of_length_le (by simp [BGS_R])
  rw [all] at g
  rw [WidthFlags.forest,g,List.append_assoc];rfl

theorem next (gd : GoodDigest) (r : Nat) (lt : r+1<BGS_R) :
    prior gd (r+1) ++ suffix ⟨r+1,lt⟩ (gd.ranks ⟨r+1,lt⟩)=prior gd r := by
  have h : 7-(r+1)<BGS_R := by change 7-(r+1)<8;omega
  have g := grow (WidthFlags.ownerAt gd) (7-(r+1)) h
  have len : 7-(r+1)+1=7-r := by change r+1<8 at lt;omega
  rw [len] at g
  rw [prior,prior,g,WidthForestRouted.suffix,if_neg (by omega : ¬r+1=0),List.append_nil]
  apply congrArg _;unfold WidthFlags.ownerAt;congr 3
  apply Fin.ext;change r+1=8-1-(7-(r+1));change r+1<8 at lt;omega

theorem narrow {s t : MachineState} (f : MemEqOutside WidthSignTrial.maskMem s t) (a : Word)
    (h : a.toNat<0x1300 ∨ 0x1318≤a.toNat) (h' : a.toNat<0x20018 ∨ 0x200d8≤a.toNat) : t.getMem a=s.getMem a := by
  exact f a (by intro q hq;simp only [WidthSignTrial.maskMem,CodebookHelpers.decodeWotsMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq;rcases hq with rfl|rfl;exact h';exact h)

theorem during {xs : List Bool} {s t : MachineState} (cap : xs.length≤184) (l : Nat)
    (frm : MemAlignedEqOutside ((0x0050,0x0c00)::bgsCurRange l::bgsBuildOwnerMem) s t)
    (h : SignFlags xs s) : SignFlags xs t := by
  intro j hj
  have addr : (WidthSignEmit.addr j).toNat=0x2001d+j := by
    simp only [WidthSignEmit.addr,BitVec.toNat_ofNat];omega
  have hal : ∀ q∈((0x50,0xc00)::bgsCurRange l::bgsBuildOwnerMem),q.1%8=0 ∧ q.2%8=0 := by
    intro q hq
    simp only [bgsBuildOwnerMem,MEMORY_BYTES,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | (unfold bgsCurRange;split_ifs <;> decide)
  have outside : ∀ q∈((0x50,0xc00)::bgsCurRange l::bgsBuildOwnerMem), (WidthSignEmit.addr j).toNat<q.1 ∨ q.2≤(WidthSignEmit.addr j).toNat := by
    intro q hq
    simp only [bgsBuildOwnerMem,MEMORY_BYTES,List.mem_cons,List.not_mem_nil,or_false] at hq
    rw [addr];rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (dsimp;omega) | (unfold bgsCurRange;split_ifs <;> dsimp <;> omega)
  rw [aligned_preserves_getByte frm hal _ (by rw [addr];omega) outside]
  exact h j hj

#print axioms count
#print axioms next
#print axioms during
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestPrefix
