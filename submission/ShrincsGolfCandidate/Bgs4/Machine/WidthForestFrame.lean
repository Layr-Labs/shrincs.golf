import ShrincsGolfCandidate.Bgs4.Machine.WidthForestOwnerBody
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFlags
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook
open Images TablesAndCtrs CodebookHelpers WidthVerifyInterface
open private verBgsLayerMem RanksAt from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev scratch : List (Nat × Nat) := WidthRoute.routeMem ++ verBgsLayerMem
abbrev DataEq (s t : MachineState) := MemEqOutside scratch s t

theorem frames_of_local {s t} (h : MemEqOutside verBgsLayerMem s t) : DataEq s t :=
  fun a ha => h a (fun r hr => ha r (List.mem_append_right _ hr))

theorem frames_of_route {s t} (h : MemEqOutside WidthRoute.routeMem s t) : DataEq s t :=
  fun a ha => h a (fun r hr => ha r (List.mem_append_left _ hr))

theorem stable_word {s t : MachineState} (h : DataEq s t) (a : Nat)
    (ok : a<3040 ∨ (0x1320≤a ∧ a<0x20000)) :
    t.getMem (BitVec.ofNat 64 a)=s.getMem (BitVec.ofNat 64 a) := by
  apply h
  intro r hr
  simp only [scratch,WidthRoute.routeMem,WidthRoute.emitMem,decodeWotsMem,verBgsLayerMem,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases hr with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> omega

theorem flags_local {s t p f} (h : MemEqOutside verBgsLayerMem s t) (v : WidthRoute.VerifyFlags p f s) :
    WidthRoute.VerifyFlags p f t := by
  have st (a : Nat) (ok : a<4096 ∨ (0x1308≤a ∧ a<0x20100)) :
      t.getMem (BitVec.ofNat 64 a)=s.getMem (BitVec.ofNat 64 a) := by
    apply h;intro r hr
    simp only [verBgsLayerMem,List.mem_cons,List.not_mem_nil,or_false] at hr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rcases hr with rfl|rfl|rfl <;> omega
  obtain ⟨pi,ci,hi⟩ := v
  refine ⟨?_,(WidthRoute.verCursor_mem _ _ (st 131104 (by decide))).trans ci,?_⟩
  · intro j hj;unfold WidthEmit.atBit
    rw [st _ (by omega)];exact pi j hj
  · intro j hj;unfold WidthEmit.atBit
    rw [st _ (by omega)];exact hi j hj

theorem move {sig pk fs gs s t} (h : DataEq s t) (prev : HtInputs sig pk fs s)
    (v : WidthRoute.VerifyFlags (WidthWire.short sig).2.1 gs t) : HtInputs sig pk gs t := by
  refine ⟨prev.rankValid,?_,?_,?_,?_,v.1,v.2.1,v.2.2⟩
  · intro j hj;rw [stable_word h _ (by omega)];exact prev.key j hj
  · intro j k hk;have bound : j.val<184 := j.isLt
    rw [stable_word h _ (by omega)];exact prev.lows j k hk
  · intro l hl
    have hl4 : l<4 := hl
    have word (n : Nat) (hn : n<128) :
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)=
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n) := by
      change t.getMem (BitVec.ofNat 64 11264 + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)=
        s.getMem (BitVec.ofNat 64 11264 + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)
      rw [bv_ofNat_add,bv_ofNat_add];exact stable_word h (11264+128*l+n) (by omega)
    have w0 := word 0 (by decide)
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at w0
    obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := prev.ht l hl
    exact ⟨w0.trans a,(word 8 (by decide)).trans b,(word 16 (by decide)).trans c,
      (word 24 (by decide)).trans d,(word 32 (by decide)).trans e,(word 40 (by decide)).trans f,
      (word 48 (by decide)).trans g,(word 56 (by decide)).trans i,(word 64 (by decide)).trans j,
      (word 72 (by decide)).trans k⟩
  · intro j;have bound : j.val<4 := j.isLt
    rw [stable_word h _ (by omega)];exact prev.ctrs j

theorem fields {sig pk fs s} (v : HtInputs sig pk fs s) : WidthRoute.VerifyFlags (WidthWire.short sig).2.1 fs s :=
  ⟨v.packed,v.cursor,v.highs⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
