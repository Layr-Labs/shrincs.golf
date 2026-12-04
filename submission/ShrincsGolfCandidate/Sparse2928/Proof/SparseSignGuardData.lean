import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardRoute
namespace ShrincsGolfCandidate.Sparse2928.SignGuardData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
def edgePtr (r:Fin 11):Word:=W (0xffdf98+56+4*r.val)
def before (a:Word):Prop:=a.toNat<0xffe178
def kept (r:Reg):Bool:=[Reg.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x24,.x25,.x27].contains r
def quiet (s t:MachineState) := (∀ r:Reg,kept r=true→t.getReg r=s.getReg r) ∧
    ∀ a:Word,SignGuardParents.protectedMem a→before a→t.getMem a=s.getMem a
private theorem small_digi (r:Fin 11) (l:Fin 4):
    SignGuardParents.protectedMem (alignToDword (SignGuardRoute.digitPtr r l)) ∧ before (alignToDword (SignGuardRoute.digitPtr r l)):=by
  unfold SignGuardParents.protectedMem SignGuardPair.area before;revert r l;decide +kernel
private theorem small_edge (r:Fin 11):
    SignGuardParents.protectedMem (alignToDword (edgePtr r)) ∧ before (alignToDword (edgePtr r)):=by
  unfold SignGuardParents.protectedMem SignGuardPair.area before;revert r;decide +kernel
theorem digitShelter (r:Fin 11) (l:Fin 4):
    SignGuardNode.protects (alignToDword (SignGuardRoute.digitPtr r l)) ∧
    before (alignToDword (SignGuardRoute.digitPtr r l)) ∧ 0xffac98≤(alignToDword (SignGuardRoute.digitPtr r l)).toNat:=by
  unfold SignGuardNode.protects SignGuardStart.protectedMem before;revert r l;decide +kernel
theorem edgeValid (r:Fin 11):accessValid (edgePtr r) 4=true:=by revert r;decide +kernel
theorem slotShelter (slot:Fin 180) (k:Fin 3):SignGuardParents.protectedMem (lane slot k):=by
  unfold SignGuardParents.protectedMem SignGuardPair.area;revert slot k;decide +kernel
theorem beforeNonlane (a:Word) (h:before a) (slot:Fin 180):nonlane a slot:=by
  intro k eq
  have f (slot:Fin 180) (k:Fin 3):0xffe178≤(lane slot k).toNat:=by revert slot k;decide +kernel
  unfold before at h;rw [eq] at h;exact (Nat.not_lt_of_ge (f _ _)) h
theorem smallOfProtected (a:Word) (h:SignGuardParents.protectedMem a):SignGuardNode.protects a:=h.1
theorem low (j:Fin 16) (k:Fin 3):SignGuardNode.protects (SignGuardPair.lane j.val k.val) ∧ before (SignGuardPair.lane j.val k.val):=by
  unfold SignGuardNode.protects SignGuardStart.protectedMem before;revert j k;decide +kernel

structure Common (s:MachineState) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12) (addr own selected:Word):Prop where
  stack:s.getReg .x2=sp
  baseSig:s.getReg .x1=0xffe178
  buf:s.getReg .x22=0xffdc98
  pad:s.getReg .x21=0xffdcd8
  one:s.getReg .x24=0x200000000
  table:s.getReg .x25=0xffab18
  address:s.getReg .x9=addr
  owner:s.getReg .x18=own
  chosen:s.getReg .x19=selected
  rowId:s.getMem 0xffaae0=W row.val
  loc:s.getMem 0xffaad8=edgePtr row
  edgeVal:s.getWord32 (edgePtr row)=(W edge.val).truncate 32
  high:s.getMem 0xffaa48=W (SignGuardRoute.upper row)
  digitPtr:s.getMem 0xffaa40=SignGuardRoute.basePtr row
  rowStart:s.getMem 0xffaa30=W (VerifyForestRows.baseSlot row.val)
  tag:s.getMem 0xffaa38=VerifyForestChain.base row.val 0 0 0
  word (l:Fin 4):s.getWord32 (SignGuardRoute.digitPtr row l)=(W (digits l).val).truncate 32

theorem Common.transport {s t:MachineState} {row:Fin 11} {edge:Fin 16} {digits:Fin 4→Fin 12} {addr own selected:Word}
    (h:Common s row edge digits addr own selected) (ok:quiet s t):Common t row edge digits addr own selected:=by
  have regs (r:Reg) (safe:kept r=true):=ok.1 r safe
  have ram (a:Word) (safe:SignGuardParents.protectedMem a) (below:before a):=ok.2 a safe below
  have word (p:Word) (safe:SignGuardParents.protectedMem (alignToDword p) ∧ before (alignToDword p)):
      t.getWord32 p=s.getWord32 p:=congrArg (fun w=>extractWord32 w (byteOffset p/4)) (ram _ safe.1 safe.2)
  constructor
  any_goals first
    | exact (regs _ (by decide)).trans h.stack | exact (regs _ (by decide)).trans h.baseSig | exact (regs _ (by decide)).trans h.buf
    | exact (regs _ (by decide)).trans h.pad | exact (regs _ (by decide)).trans h.one | exact (regs _ (by decide)).trans h.table
    | exact (regs _ (by decide)).trans h.address | exact (regs _ (by decide)).trans h.owner | exact (regs _ (by decide)).trans h.chosen
    | exact (word _ (small_edge _)).trans h.edgeVal
  any_goals first
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.rowId
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.loc
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.high
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.digitPtr
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.rowStart
    | exact (ram _ (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans h.tag
  intro l;exact (word _ (small_digi _ _)).trans (h.word l)
end ShrincsGolfCandidate.Sparse2928.SignGuardData
