import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteFlags
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyInterface
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers TablesAndCtrs Images WidthBits WidthEmit WidthVerifyInterface Wire Scheme
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private theorem outside {a : Nat} (ha : a<2^64) (h₁ : a<3040 ∨ 3064≤a)
    (h₂ : a<0x1300 ∨ 0x1318≤a) (h₃ : a<0x20000 ∨ 0x200d8≤a) :
    ∀ r∈routeMem,(BitVec.ofNat 64 a).toNat<r.1 ∨ r.2≤(BitVec.ofNat 64 a).toNat := by
  intro r hr
  have hs : (BitVec.ofNat 64 a).toNat=a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
  rw [hs]
  simp only [routeMem,decodeWotsMem,emitMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> assumption

theorem inputs_frame {sig pk fs fs' s t} (old : HtInputs sig pk fs s) (mem : MemEqOutside routeMem s t)
    (view : VerifyFlags (WidthWire.short sig).2.1 fs' t) : HtInputs sig pk fs' t := by
  refine ⟨old.rankValid,?_,?_,?_,?_,view.1,view.2.1,view.2.2⟩
  · intro i hi
    exact (mem _ (outside (a:=32+8*i) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))).trans (old.key i hi)
  · intro j i hi
    have hj : j.val<184 := j.isLt
    exact (mem _ (outside (a:=96+16*j.val+8*i) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))).trans (old.lows j i hi)
  · intro l hl
    have keep (k : Nat) (hk : k≤72) :
        t.getMem (ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k) =
          s.getMem (ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k) := by
      change t.getMem (BitVec.ofNat 64 0x2c00+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k)=s.getMem (BitVec.ofNat 64 0x2c00+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k)
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
      exact mem _ (outside (a:=0x2c00+128*l+k) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))
    have h0 := keep 0 (by decide)
    rw [show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at h0
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := old.ht l hl
    exact ⟨h0.trans h1, (keep 8 (by decide)).trans h2,(keep 16 (by decide)).trans h3,
      (keep 24 (by decide)).trans h4,(keep 32 (by decide)).trans h5,(keep 40 (by decide)).trans h6,
      (keep 48 (by decide)).trans h7,(keep 56 (by decide)).trans h8,(keep 64 (by decide)).trans h9,(keep 72 (by decide)).trans h10⟩
  · intro j
    have hj : j.val<4 := j.isLt
    exact (mem _ (outside (a:=4944+8*(j.val+1)) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))).trans (old.ctrs j)

theorem routed_verify_inputs (sig : WidthWire.Short) (pk : PublicKey) (fs : List Bool)
    (l : Layer) (ans : BitVec 256) (s : MachineState) (pc : s.pc=0x14a4#64)
    (arg : s.getReg .x10=BitVec.ofNat 64 l.val) (gp : s.getReg .x3=BitVec.ofNat 64 l.val)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64) (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (count : fs.length=htSigBase l.val) (hin : HtInputs sig pk fs s) :
    ∃ k c t,k≤1650 ∧ c≤1790 ∧ Steps WidthImages.verifyImage s k c t ∧ t.pc=0x14a8#64 ∧
      RegsPreserved routeClob s t ∧ MemEqOutside routeMem s t ∧
      (match WidthBook.decode l.val ans with
       | none => t.getReg .x10=0#64 ∧ HtInputs sig pk fs t
       | some v => t.getReg .x10=1#64 ∧ Digits l v t ∧ HtInputs sig pk (fs++WidthFlags.ht l.val v) t) := by
  obtain ⟨k,c,t,kb,cb,steps,ret,regs,mem,flags⟩ :=
    routed_verify_flags (WidthWire.short sig).2.1 fs l ans s pc arg gp hin.ht a0 a1 count ⟨hin.packed,hin.cursor,hin.highs⟩
  refine ⟨k,c,t,kb,cb,steps,ret,regs,mem,?_⟩
  cases hv : WidthBook.decode l.val ans with
  | none => simp only [FlagResult,hv] at flags;exact ⟨flags.1,inputs_frame hin mem flags.2⟩
  | some v => simp only [FlagResult,hv] at flags;exact ⟨flags.1,flags.2.1,inputs_frame hin mem flags.2.2⟩

#print axioms routed_verify_inputs
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
