import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteEmitters
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers TablesAndCtrs Images WidthBits WidthEmit
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Packed input, current verifier cursor and reconstructed high-bit map. -/
def VerifyFlags (p : BitVec 119) (fs : List Bool) (s : MachineState) : Prop :=
  Packed s.getMem p ∧ verCursor s=lanes fs ∧ Highs s.getMem fs p

/-- Byte-per-flag memory consumed by the native signing serializer. -/
def SignFlags (fs : List Bool) (s : MachineState) : Prop :=
  ∀ j<fs.length,s.getByte (WidthSignEmit.addr j)=BitVec.ofNat 8 (fs.getD j false).toNat

theorem verifyFlags_frame {p fs s t} (frm : MemEqOutside decodeWotsMem s t)
    (init : VerifyFlags p fs s) : VerifyFlags p fs t := by
  have equal (a : Word) (h : a.toNat<0x1300 ∨ 0x1318≤a.toNat) :
      t.getMem a=s.getMem a := frm a (by intro r hr;simp only [decodeWotsMem,List.mem_singleton] at hr;subst r;exact h)
  obtain ⟨pi,ci,hi⟩ := init
  refine ⟨?_,(verCursor_mem _ _ (equal _ (by decide))).trans ci,?_⟩
  · intro j hj;unfold atBit
    rw [equal _ (by simp only [BitVec.toNat_ofNat];omega)]
    exact pi j hj
  · intro j hj;unfold atBit
    rw [equal _ (by simp only [BitVec.toNat_ofNat];omega)]
    exact hi j hj

theorem verifyFlags_append {p fs extra s t} (budget : fs.length+extra.length≤184)
    (init : VerifyFlags p fs s) (eff : verifyEffect s fs.length extra t) :
    VerifyFlags p (fs++extra) t := by
  obtain ⟨w,flags,mem⟩ := eff
  obtain ⟨pi,ci,hi⟩ := init
  have out := append_highs extra.length s.getMem fs w p budget ci pi hi
  change maskList extra.length w=extra at flags
  rw [flags] at out
  unfold VerifyFlags verCursor
  rw [mem];exact out

theorem signFlags_frame {fs s t} (max : fs.length≤184) (frm : MemEqOutside decodeWotsMem s t)
    (init : SignFlags fs s) : SignFlags fs t := by
  intro j hj
  have outside : ∀ r∈decodeWotsMem,(WidthSignEmit.addr j).toNat<r.1 ∨ r.2≤(WidthSignEmit.addr j).toNat := by
    intro r hr
    simp only [decodeWotsMem,List.mem_singleton] at hr;subst r
    simp only [WidthSignEmit.addr,BitVec.toNat_ofNat];omega
  rw [frm.getByte (by decide) _ outside];exact init j hj

theorem signFlags_append {fs extra s t} (budget : fs.length+extra.length≤184)
    (init : SignFlags fs s) (eff : signEffect s fs.length extra t) : SignFlags (fs++extra) t := by
  intro j hj
  rw [List.length_append] at hj
  have small : (WidthSignEmit.addr j).toNat=0x2001d+j := by
    simp only [WidthSignEmit.addr,BitVec.toNat_ofNat];omega
  rw [eff,small]
  by_cases earlier : j<fs.length
  · rw [if_neg (by omega),init j earlier]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left earlier]
  · rw [if_pos (by omega),show 0x2001d+j-(0x2001d+fs.length)=j-fs.length by omega]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : fs.length≤j)]

def FlagResult (View : List Bool → MachineState → Prop) (l : Layer) (ans : BitVec 256)
    (fs : List Bool) (u : MachineState) : Prop := match WidthBook.decode l.val ans with
  | none => u.getReg .x10=0#64 ∧ View fs u
  | some v => u.getReg .x10=1#64 ∧ Digits l v u ∧ View (fs++WidthFlags.ht l.val v) u

theorem flags_of_routed (View : List Bool → MachineState → Prop) (effect : Effect)
    (keep : ∀ {fs s t},fs.length≤184 → MemEqOutside decodeWotsMem s t → View fs s → View fs t)
    (add : ∀ {fs xs s t},fs.length+xs.length≤184 → View fs s → effect s fs.length xs t → View (fs++xs) t)
    {l : Layer} {ans fs s t} (count : fs.length=htSigBase l.val) (init : View fs s)
    (out : Routed l ans effect s t) : FlagResult View l ans fs t := by
  have bound := (by decide : ∀ j : Layer,htSigBase j.val+htL j.val+htHeight j.val≤184) l
  cases h : WidthBook.decode l.val ans with
  | none =>
    simp only [Routed,h] at out
    simp only [FlagResult,h];exact ⟨out.1,keep (by omega) out.2 init⟩
  | some v =>
    simp only [Routed,h] at out
    obtain ⟨ok,digits,a,b,c,d,memA,openB,memC,openD,memT⟩ := out
    have nc : (WidthFlags.chains l.val v).length=htL l.val := by simp [WidthFlags.chains]
    have nh : (WidthFlags.auth (htHeight l.val)).length=htHeight l.val := by simp [WidthFlags.auth]
    have a0 := keep (by omega) memA init
    rw [←count] at openB
    have b0 := add (by omega) a0 openB
    have lc : (fs++WidthFlags.chains l.val v).length = htSigBase l.val+htL l.val := by rw [List.length_append,count,nc]
    have c0 := keep (by omega) (s:=b) (t:=c) (fun x _ => memC x) b0
    rw [←lc] at openD
    have d0 := add (by omega) c0 openD
    have t0 := keep (by simp only [List.length_append,nc,nh];omega) (s:=d) (t:=t) (fun x _ => memT x) d0
    simp only [FlagResult,h]
    exact ⟨ok,digits,by simpa only [WidthFlags.ht,List.append_assoc] using t0⟩

theorem routed_verify_flags (p : BitVec 119) (fs : List Bool) (l : Layer) (ans : BitVec 256)
    (s : MachineState) (pc : s.pc=back false-4) (arg : s.getReg .x10=BitVec.ofNat 64 l.val)
    (gp : s.getReg .x3=BitVec.ofNat 64 l.val) (params : HtParamsTableAt s)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64) (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (count : fs.length=htSigBase l.val) (init : VerifyFlags p fs s) :
    ∃ k c t,k≤1650 ∧ c≤1790 ∧ Steps WidthImages.verifyImage s k c t ∧ t.pc=back false ∧
      RegsPreserved routeClob s t ∧ MemEqOutside routeMem s t ∧ FlagResult (VerifyFlags p) l ans fs t := by
  have cur : verCursor s≤htSigBase l.val := init.2.1 ▸ count ▸ lanes_le_length fs
  obtain ⟨k,c,t,kb,cb,st,ret,regs,mem,out⟩ :=
    routed_wots false verCursor verifyEffect verCursor_mem verifyEmitter l ans s pc arg gp params a0 a1 cur
  exact ⟨k,c,t,kb,cb,st,ret,regs,mem,flags_of_routed (VerifyFlags p) verifyEffect (fun _ => verifyFlags_frame) verifyFlags_append count init out⟩

theorem routed_sign_flags (fs : List Bool) (l : Layer) (ans : BitVec 256)
    (s : MachineState) (pc : s.pc=back true-4) (arg : s.getReg .x10=BitVec.ofNat 64 l.val)
    (gp : s.getReg .x3=BitVec.ofNat 64 l.val) (params : HtParamsTableAt s)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64) (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (count : fs.length=htSigBase l.val) (init : SignFlags fs s) :
    ∃ k c t,k≤1650 ∧ c≤1790 ∧ Steps WidthImages.signImage s k c t ∧ t.pc=back true ∧
      RegsPreserved routeClob s t ∧ MemEqOutside routeMem s t ∧ FlagResult SignFlags l ans fs t := by
  obtain ⟨k,c,t,kb,cb,st,ret,regs,mem,out⟩ :=
    routed_wots true (fun _ => 0) signEffect (fun _ _ _ => rfl) signEmitter l ans s pc arg gp params a0 a1 (Nat.zero_le _)
  exact ⟨k,c,t,kb,cb,st,ret,regs,mem,flags_of_routed SignFlags signEffect signFlags_frame signFlags_append count init out⟩

#print axioms routed_verify_flags
#print axioms routed_sign_flags
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
