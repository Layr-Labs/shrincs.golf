import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowEntry
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestTiers
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestClose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestRuntime
open VerifyForestEdge (wn)
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxRecDepth 15000
set_option maxHeartbeats 850000

def pins := pinWord pinned (sp+48) result
shrincs_block close := symRunAux {} (Images.verifyCode.drop 469) 0x1754 9 pins
def previous (l:Fin 11) : Fin 11:=⟨l.val-1,by omega⟩
def Stored (s:MachineState) (cur:Node129) := s.getMem result=cur.1 ∧ s.getMem (result+8)=cur.2.1 ∧ s.getMem (result+16)=topBit64 cur.2.2

theorem SourceMove {s t c p} (h:Source s c p) (fr:∀a:Word,reader.toNat≤a.toNat→t.getMem a=s.getMem a) : Source t c p := by
  have read (a:Word) (lim:reader.toNat≤(alignToDword a).toNat) : t.getWord32 a=s.getWord32 a :=by unfold MachineState.getWord32;rw [fr _ lim]
  refine ⟨⟨⟨(fr _ (by decide)).trans h.readerFields.pos,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · exact (congrArg BitVec.toNat (read _ (by decide))).trans h.readerFields.initial
  · intro j
    exact (congrArg BitVec.toNat (read _ (by revert j;decide +kernel))).trans (h.readerFields.owners j)
  · intro j
    exact (congrArg BitVec.toNat (read _ (by revert j;decide +kernel))).trans (h.readerFields.edges j)
  · intro j k
    exact (congrArg BitVec.toNat (read _ (by revert j k;decide +kernel))).trans (h.readerFields.middle j k)
  · intro k
    exact (congrArg BitVec.toNat (read _ (by revert k;decide +kernel))).trans (h.readerFields.terminal k)
  · intro j
    obtain ⟨lo,hi,bit⟩:=h.signatureNodes j
    have bounds : ∀j:Fin 180,reader.toNat≤(VerifyWirePayload.slot j).toNat ∧ reader.toNat≤(VerifyWirePayload.slot j+8).toNat ∧ reader.toNat≤(VerifyWirePayload.slot j+16).toNat :=by decide +kernel
    exact ⟨(fr _ (bounds j).1).trans lo,(fr _ (bounds j).2.1).trans hi,(fr _ (bounds j).2.2).trans bit⟩

theorem finish (s:MachineState) (l:Fin 11) (co:DigestGate.Coordinates) (p:Wire.Decoded) (x:Node129)
    (pc:s.pc=0x1754) (rs:Registers s l (address co l)) (cache:Cache s l co p)
    (lo:s.getReg .x30=x.1) (hi:s.getReg .x29=x.2.1) (bit:s.getReg .x31=topBit64 x.2.2) :
    let t:=close.res.toState s
    Steps Images.verifyImage s 9 9 t ∧ Stored t x ∧ VerifyForestCarry.Aux t ∧ (∀a:Word,external a→t.getMem a=s.getMem a) ∧
      (if l.val=0 then t.pc=0x1b80 ∧ t.getReg .x2=sp ∧ t.getReg .x19=result ∧ t.getReg .x18=reader
       else RowStart t (previous l) (some x)) := by
  intro t
  have p48:s.getMem (sp+48)=result:=cache.saves 5
  have pinsEq:=pinWord_entry (pin_entry (init_entry s pc) rs.stack) p48
  have tr:=block_steps close (codeAt_drop Images.verifyImage 0x1754 469 rfl (by decide)) trivial pinsEq
  have stored:Stored t x:=⟨lo,hi,bit⟩
  have m (a:Word) (sep:a=sp+48 ∨ ((a.toNat<result.toNat ∨ result.toNat+24≤a.toNat) ∧ a≠sp+48)) : t.getMem a=s.getMem a :=by
    rcases sep with eq|⟨notRes,away⟩
    · subst a;exact p48.symm
    · change (if a=0xffeaf8 then _ else if a=0xffeaf0 then _ else if a=0xffeae8 then _ else if a=0xffe7d0 then _ else s.getMem a)=_
      have n1:a≠0xffeaf8:=by intro e;subst a;revert notRes;decide +kernel
      have n2:a≠0xffeaf0:=by intro e;subst a;revert notRes;decide +kernel
      have n3:a≠0xffeae8:=by intro e;subst a;revert notRes;decide +kernel
      rw [if_neg n1,if_neg n2,if_neg n3,if_neg (show a≠0xffe7d0 from away)]
  have saved (k:Fin 7):t.getMem (spillAt k)=spillValue l k := by
    apply (m _ (by fin_cases k <;> first | exact Or.inl rfl | (right;decide +kernel))).trans
    exact cache.saves k
  have aux:VerifyForestCarry.Aux t:=⟨rs.mask,rs.one,saved 0,saved 4,saved 5⟩
  have fr (a:Word) (ok:external a):t.getMem a=s.getMem a :=by
    apply m;right
    change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat) at ok
    exact ⟨by change a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat;omega,by rintro rfl;revert ok;decide +kernel⟩
  have next:t.pc=if CmpOp.eq.eval (s.getReg .x27) 0 then 0x1b80 else 0x1778 :=rfl
  rw [rs.row,show CmpOp.eq.eval (wn l.val) 0=decide (l.val=0) from
    (by decide +kernel : ∀ z:Fin 11,CmpOp.eq.eval (wn z.val) 0=decide (z.val=0)) l] at next
  have rd:t.getReg .x18=reader:=cache.saves 4
  refine ⟨tr,stored,aux,fr,?_⟩
  by_cases zero:l.val=0
  · simp only [zero,if_true,decide_true] at next ⊢
    exact ⟨next,rfl,rfl,rd⟩
  · simp only [zero,if_false,decide_false,Bool.false_eq_true] at next ⊢
    have previousOffset : ∀z:Fin 11,z.val≠0 → offset z.val+5=offset (previous z).val :=by decide +kernel
    have previousLayer : ∀z:Fin 11,z.val≠0→wn z.val+0xffffffffffffffff=wn (previous z).val :=by decide +kernel
    have f:t.getReg .x6=offset (previous l).val :=by
      change s.getMem (sp+56)+5=_
      rw [show s.getMem (sp+56)=offset l.val from cache.saves 6,previousOffset l zero]
    have ly:t.getReg .x10=wn (previous l).val:=by
      change s.getReg .x27+0xffffffffffffffff=_
      rw [rs.row,previousLayer l zero]
    refine ⟨⟨next,rfl,f,rs.nodes,rs.zeros,ly,rd,rs.ten,rs.digitBase,rs.three,saved 1,saved 2,saved 3⟩,
      rs.stride,rfl,rs.capEnd,?_,?_⟩
    · have lt:(previous l).val<10 :=by have:=l.isLt;change l.val-1<10;omega
      simp [lt]
    · intro y eq;cases eq;exact stored

end ShrincsGolfCandidate.Sparse2928.VerifyForestClose
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestClose.finish
