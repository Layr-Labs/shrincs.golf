-- Modified 2026-12-18 by Kasimir. Account for the new path moduli, storage and list bounds.
-- Modified 2026-12-18 by Kasimir. Adapt caller to the direct signer image and clipped offer.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.Match.Machine.MulAddCode
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
open Packed.Setup (pair radix changed regs decrement split32)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {im : Image} {pc : Word} {u d z a n i : Nat} {s t : MachineState}
proof_archive 4117 "lVfbbttGEH33VyxQBCAtVliSiizZcYC6yFvdFk1QIDAUgpelSZjiCrzYjtDnoH0r+gPpQ4G2v+Uv6cwu90L6ElcGLM7uzJk5MzuzVMZywuqOOD3JyJ4ck+/jziXHpyR/U3fNR4LLM7I/lOLbju1w6SADs6TPHzA769Mr1hk7KY8Md1Vco6WyIj/iwvHpASF3n//J+5qU5PS1CKsn5bzilwFxyq+DD/LZ9YjWwRge1gEwo5Z/V25Lg2YB5Oc80+t3n/896ArGG7YlFbtmFXEKJLcnr0jwIcNQHfie7V3p8BRIAufkIzgr4mtGatQWGuTutz8JlbuEb9llrHQKXHSAucCIKsj9FS4BfA3ANe/m211DHGXnKsOrxwxnvjRVZs0Nudjxm6jt03RzYlBkGIpg3EUDR12JKVvMIXFEuXp3zsSBGBIA3GV9sPx3v/5t1BJ5AIyerNGgN4ZM412clp2NqkuVjWG3POurvrU1ZelMCdpyuwPmYOBJZsV+o+nelFlXAEMku4Dq/AWgIF6D2AtxqQgHH5x+tnDFok+DhYhDLIbC7bty16KNIpN/k2UNoL1YwS4V2vR2SeEjIIZtsa6eZ2S5ODRezt+c//DT++js/bs3bzWbsu5Ycx1XURq3DB2+OnlNMpaWGdOk2nIPW0+TcgrIEGTpFRH+JEcK4iTTloj1DwOZ/2w4yXef/hhZyOQsqWsSASHizn3FMHClC1Uxab2iygXGFgpLEdig5j6di8li9lCCEtiKGs63clKpiSPitSbcC2LX7oia4hkdRdOecGO7NTN2lpIhkfVpV/Ia1m7KroClX8ieNRznEPasdOYNtl7Db84gfPUNnTyQQzvsbcApCzAWYSFAW/AbE7IjBsNkkkP3TGY5yRtIT5NXYmSKj8TRFDTQaLYLpPF011AbASX6kdfVR0UN9TzLZlDbVWUXlXkrCmgZ3X36Hes13/ZVFLctTzdCI+V12zWQSt4MEWu7C1SPsyyCaeEpU3wui7mP/wL48yXMeBrKM/J/GunBYWlm4qNHajw2LQn2zBkaDpuZnY8etdF4tSWBFy9GeKN2Nr6hmovDSdMqJ+4DwczI6nDUzNqROuw86eKyxvs88uy/gnlF4kVw06LqZR83mexPSP39K6/Fg+Xksm9FzPKeSsy7wzmHG5PXjDhDnxB4M3Hl2wQh22E3quG64znceOJWtF4g5HVpemx0VzNx5Q5RWF3jmpI6olmgQ+SpmS1kExSZ6867Jq5bUjAFl9hwduu4pqTPwEsALy3i+pJ9sbcRI4KrnjDL5ottrK0SnQiRCdVRkEX8asrLohsnBoe2ZLAfGAD+wGCvy5okT6CNY/kCHNYOcbCoiLIRXNHD6AwWsVdUXpF6xdVw8szFgG+lQ1wxw46e5lB1njrahPR1zquMGL3H5tiFNYM22ksivUyS/rgbo2jG6oPIrBYDynT4/a6ecDPO4DaFm6hmJ/fZnUyojVokQZ+TaTClJt+C79Mx3Tbs4USCKaPfVfHXQtvFTfctz7A235UtHJGzsvuZpeKtApAvQJveYu/4QXL0VRh49Nb3V0ES0FBKeZ7Csz9IoBe+DNdaWsKzlAagNaga5TwPfQX7MqH+yrdMQUq0dKSlAWgR0MDySmlgTOmCLhQsPq8WYm8jKFc8zp7D2E+WK40IztdaCugaPkryw+VqqQP1we6IWoH6T5oe0aPQ7IEm1ZKxk0BT0zXkUkkhmK60kxBMY2qyAdmzapDneQB87O21lZ6a3T7jQCzsWglEXYx8Bc+UGcSE93XWPiPlMKTDUJWNwp0XiiJKlK5vaokBU/4t6/rdPAVxnjV8R1YwvuMrRvxQlhh/oLRKWxd8NiOOhgFBUXWFUTqom5ZAfQsKRYsLiGnF4kYguNZP2/oSfgsdC7z5IJ2SlwFiw9vbwX8="
shrincs_block startB := symRun {} startCode 0x1000#64 14
shrincs_block loadB := symRun {} loadCode 0x1000#64 17
shrincs_block nextB := symRun {} nextCode 0x1000#64 3
shrincs_block boundsB := symRun {} boundsCode 0x1000#64 2
theorem start_run (hc : CodeAt im pc startCode) (hp : s.pc = pc)
    (hu : 4 ≤ u) (hv : u ≤ 6) (lg : s.getMem 0x1118#64 = W u) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = pc+56 ∧ t.getReg .x3 = W (fAddr u) ∧
      t.getReg .x4 = W (u+4) ∧ t.getReg .x5 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc startB (by decide) hc s hp (by simp [Result.obligs,startB.res,Oblig.all]),
    bv_reloc_pc0 pc 56,?_,?_,rfl,rfl,rfl,fun _ => rfl⟩
  all_goals
    simp only [SymState.toState_getReg,startB.res,RegFile.get,E.eval,BinOp.eval]
    rw [lg]
    interval_cases u <;> rfl
theorem encoded (x : Nat) : bytes (n := 8) (W x) = bytesLE x 8 := by
  unfold bytes bytesLE
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  interval_cases j <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
def records (u d n : Nat) := (List.range' d n).flatMap fun k => wordsLE (fRow u k)
theorem table_eq (u : Nat) : fTable u = records u 0 (u+4) := by
  simp only [fTable,records,wordsLE,List.range_eq_range',encoded]
structure Row (s : MachineState) (u d z : Nat) : Prop where
  caps : s.getMem (W (stateAddr (2^d+z))) = pair (fLimit u d) (fMod u d)
  addrs : s.getMem (W (stateAddr (2^d+z)+8)) = pair (ent u d z) (buf u d z)
  index : s.getMem (W (stateAddr (2^d+z)+16)) = W z
  count : s.getMem (W (stateAddr (2^d+z)+24)) = 0
  pend : s.getMem (W (stateAddr (2^d+z)+32)) = 0
  height : s.getMem (W (stateAddr (2^d+z)+40)) = W (u+3-d)
  rem : s.getMem (W (stateAddr (2^d+z)+48)) = W (radix (fMod u d))
structure CursorAt (s : MachineState) (u d z : Nat) : Prop where
  dst : s.getReg .x9 = W (stateAddr (2^d+z))
  inc : s.getReg .x5 = 1
  caps : s.getReg .x13 = pair (fLimit u d) (fMod u d)
  addrs : s.getReg .x14 = pair (ent u d z) (buf u d z)
  index : s.getReg .x15 = W z
  height : s.getReg .x16 = W (u+3-d)
  rem : s.getReg .x17 = W (radix (fMod u d))
  stride : s.getReg .x18 = pair (fEntryStep u d) (fBucketStep u d)
  step : s.getReg .x19 = 0
  count : s.getReg .x20 = W (2^d-z)
theorem pack (x y : Nat) : W x + (W y <<< (32 : Nat)) = pair x y := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft,pair,Setup.W,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl
theorem load (hc : CodeAt im pc loadCode) (hp : s.pc = pc)
    (al : a%8 = 0) (hi : a+64 ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (dst : s.getReg .x9 = W (stateAddr (2^d))) (inc : s.getReg .x5 = 1)
    (count : s.getReg .x4 = W (n+1)) (hd : d+n = u+3) (hn : n+1 < 2^64)
    (h : DataAt (records u d (n+1)) a s) :
    ∃ t, Steps im s 17 17 t ∧ t.pc = pc+68 ∧ RegsPreserved changed s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ CursorAt t u d 0 ∧ DataAt (records u (d+1) n) (a+64) s := by
  change DataAt (wordsLE (fRow u d) ++ records u (d+1) n) a s at h
  simp only [fRow,wordsLE,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append] at h
  obtain ⟨x,h⟩ := Setup.pop h
  obtain ⟨y,h⟩ := Setup.pop h
  obtain ⟨e,h⟩ := Setup.pop h
  obtain ⟨b,h⟩ := Setup.pop h
  obtain ⟨de,h⟩ := Setup.pop h
  obtain ⟨db,h⟩ := Setup.pop h
  obtain ⟨r,h⟩ := Setup.pop h
  obtain ⟨k,h⟩ := Setup.pop h
  have run := symRun_reloc loadB (by decide) hc s hp (by
    unfold MEMORY_BYTES at hi
    simp only [Result.obligs,loadB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 68,SymState.regsPreserved rfl s _,fun _ => rfl,
    ⟨dst,inc,?_,?_,rfl,?_,?_,?_,rfl,?_⟩,h⟩
  all_goals
    simp only [SymState.toState_getReg,loadB.res,RegFile.get,E.eval,BinOp.eval,reg,
      BitVec.reduceToNat,Nat.reduceMod,ent,buf,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
      W,bv_ofNat_add a 8,bv_ofNat_add a 16,bv_ofNat_add a 24,bv_ofNat_add a 32,
      bv_ofNat_add a 40,bv_ofNat_add a 48,bv_ofNat_add a 56]
  · rw [x,y]; exact pack _ _
  · rw [e,b]; exact pack _ _
  · rw [count,W,bv_add_neg_one hn,show u+3-d = n by omega]
  · exact r
  · rw [de,db]; exact pack _ _
  · exact k
theorem Row.keep (h : Row s u d z)
    (keep : ∀ p : Word, stateAddr (2^d+z) ≤ p.toNat → p.toNat < stateAddr (2^d+z+1) →
      t.getMem p = s.getMem p) (hi : 2^d+z < 1024) : Row t u d z := by
  constructor
  all_goals
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] <;> unfold stateAddr <;> omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]; unfold stateAddr; omega)]
  exacts [h.caps,h.addrs,h.index,h.count,h.pend,h.height,h.rem]
theorem turn (hc : CodeAt im pc turnCode) (hp : s.pc = pc)
    (hz : z < 2^d) (hi : 2^(d+1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = (if z+1 = 2^d then pc+52 else pc) ∧
      RegsPreserved changed s t ∧ CursorAt t u d (z+1) ∧ Row t u d z ∧
      Setup.Frame s t (2^d+z) (2^d+z+1) := by
  rw [pow_succ] at hi
  have run := symRun_reloc Setup.loop (by decide) hc s hp (by
    simp only [Result.obligs,Setup.loop.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := Setup.loop.res.st.toState s (Setup.loop.res.pc.eval s + (pc-0x1000#64))
  let p := W (stateAddr (2^d+z))
  have mem (q : Word) : t.getMem q =
      if q = p+48#64 then s.getReg .x17 else if q = p+40#64 then s.getReg .x16 else
      if q = p+32#64 then 0 else if q = p+24#64 then 0 else
      if q = p+16#64 then s.getReg .x15 else if q = p+8#64 then s.getReg .x14 else
      if q = p then s.getReg .x13 else s.getMem q := by
    simp only [t,SymState.toState_getMem,Setup.loop.res,memEval,Addr.eval,E.eval,r.dst,BitVec.add_zero]
    rfl
  have cnt : s.getReg .x20 = W (2^d-(z+1)+1) := by rw [r.count]; congr 1; omega
  refine ⟨t,run,?_,SymState.regsPreserved rfl s _,⟨?_,r.inc,r.caps,?_,?_,?_,r.rem,r.stride,r.step,?_⟩,?_,?_⟩
  · simp only [t,SymState.toState_pc,Setup.loop.res,E.eval,BinOp.eval,CmpOp.eval,cnt,
      decrement (n := 2^d-(z+1)) (by omega),decide_eq_true_eq]
    split_ifs
    · omega
    · exact (bv_reloc_pc0 pc 0).trans (BitVec.add_zero _)
    · exact bv_reloc_pc0 pc 52
    · omega
  · change s.getReg .x9 + 64#64 = _
    rw [r.dst,W,bv_ofNat_add (stateAddr (2^d+z)) 64,← Nat.add_assoc]; rfl
  · change s.getReg .x14 + s.getReg .x18 = _
    rw [r.addrs,r.stride]
    simp only [pair,Setup.W,← BitVec.ofNat_add,ent,buf,Nat.succ_mul,Nat.mul_add]
    congr 1; omega
  · change s.getReg .x15 + s.getReg .x5 = _
    rw [r.index,r.inc]; exact bv_ofNat_add _ 1
  · change s.getReg .x16 + s.getReg .x19 = _
    rw [r.step,add_zero,r.height]
  · change s.getReg .x20 + 0xffffffffffffffff#64 = _
    rw [cnt,W,bv_add_neg_one (by omega)]
  · constructor <;> simp +decide only [W,← bv_ofNat_add,mem,p,r.caps,r.addrs,r.index,r.height,r.rem,
      BitVec.add_right_inj,BitVec.self_eq_add_right,BitVec.add_right_eq_self,ite_false,ite_true]
  · intro q h
    have hh := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 48) : q ≠ p+W x := by
      intro eq
      rw [eq,show p+W x = W (stateAddr (2^d+z)+x) from bv_ofNat_add _ _,
        bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at hh
      simp only [stateAddr] at hh; omega
    rw [mem,if_neg (miss 48 (by decide)),if_neg (miss 40 (by decide)),if_neg (miss 32 (by decide)),
      if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (by simpa [W] using miss 0 (by decide))]
theorem inner {s : MachineState} {z : Nat} (hc : CodeAt im pc turnCode) (hp : s.pc = pc)
    (hz : z < 2^d) (hi : 2^(d+1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, Steps im s (13*(2^d-z)) (13*(2^d-z)) t ∧ t.pc = pc+52 ∧
      RegsPreserved changed s t ∧ t.getReg .x9 = W (stateAddr (2^(d+1))) ∧
      (∀ j, z ≤ j → j < 2^d → Row t u d j) ∧ Setup.Frame s t (2^d+z) (2^(d+1)) := by
  obtain ⟨v,run,pv,gv,rr,row,fv⟩ := turn hc hp hz hi r
  have dbl := pow_succ 2 d
  by_cases e : z+1 = 2^d
  · rw [if_pos e] at pv
    have eq : 2^(d+1) = 2^d+z+1 := by omega
    rw [show 2^d-z = 1 by omega,eq]
    exact ⟨v,run,pv,gv,rr.dst,fun j x y => by rw [show j = z by omega]; exact row,fv⟩
  rw [if_neg e] at pv
  obtain ⟨t,rt,pt,gt,dt,rows,ft⟩ := inner hc pv (by omega : z+1 < 2^d) hi rr
  rw [show 13*(2^d-z) = 13+13*(2^d-(z+1)) by omega]
  refine ⟨t,run.trans rt,pt,fun x h => (gt x h).trans (gv x h),dt,?_,
    Setup.Frame.chain fv ft (by omega) (by omega)⟩
  intro j x y
  by_cases eq : j = z
  · subst j
    exact row.keep (fun q _ h => ft q (by simp; exact Or.inl h)) (by omega)
  exact rows j (by omega) y
termination_by 2^d-z
decreasing_by omega
proof_archive 13422 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
proof_archive 984 "rVLLitswFN3PV9xNwaHCMw6ltOmkgdKBLtKStjBdhGDk+CYSxJIjKQ8Tsh36Ad3PstMv6L6fki/pla14ntBNjcG6r3OuznGOM1DcGL2BCKEHowvlOuELvT7sEDbSCVj7IMJ4HVt032ROqaT7qnM3er0/cQK1wSIgpiU3zt7DPQF6lM5xqM8gCsTYidfQb9NEAofvP0OcPN2WHNtaxA/ynXQPm8/82llFTQZnUiEcrm8GKavfw/Uvyv/5DbwsFxXQ9CVOY1ymepbO0Q1t9j7FZY0vlTMaJAhZh1YWJYwbJhbWZkIyK4hZwrmXhlhBFzjnk3qkPv4/uqSle/ni+T8ZHwHUWk1au7xPCo1NNSkUbS1UliwbSuuCbxGdevCJtxaWKzfi0lhIgEo0Ehe8DLZ3/Hj/QUsADWZkVTrlFi0IgrXuWbe26vzN29v7akUijY8gTOFmxASTDtMZX1isT86skPk1YxLwYoHFIKU1mswC1dwJH09a4MC5JdKtHVt32p0MfDEIxOcGkdEt40LnXotbhZYrXGGjz85r85FPBf1OXx13uIddRgg5AmagGp0o90jGfdDuc40FFjIvTZijbgWHqx9PVytfPYrXLNv0Mam+IHWRDnBv8b8="
variable {im : Image} {pc : Word} {u d z i j st eb : Nat} {s t : MachineState}
  {es ds : List PEnt} {e : PEnt} {tip : Bool}
structure Extra (s : MachineState) (i j : Nat) (e : PEnt) : Prop where
  bit : s.getMem (W (Guard.slot i j+24)) = W (nodeHiBit e.v)
  mid : NodeAt s (W (Guard.slot i j)) e.mid
theorem Extra.keep (x : Extra s i j e) (hi : i < 1024) (hj : j < 32)
    (h : ∀ q : Word, 0xa40000 ≤ q.toNat → q.toNat < 0xb40000 → t.getMem q = s.getMem q) :
    Extra t i j e := by
  obtain ⟨_,lo,up,_⟩ := slot_room hi hj
  have eq (n : Nat) (hn : n ≤ 24) : t.getMem (W (Guard.slot i j+n)) = s.getMem (W (Guard.slot i j+n)) :=
    h _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨(eq 24 (by decide)).trans x.bit,(eq 0 (by decide)).trans x.mid.1,?_,?_⟩
  · rw [← x.mid.2.1,W,bv_ofNat_add _ 8]; exact eq 8 (by decide)
  · rw [← x.mid.2.2,W,bv_ofNat_add _ 16]; exact eq 16 (by decide)
structure Bank (s : MachineState) (eb i : Nat) (tip : Bool) (es : List PEnt) : Prop where
  data : Saved s eb tip (es.map narrow)
  aux : ∀ j < es.length, Extra s i j (es.getD j default)
theorem Bank.entry (h : Bank s eb i tip es) (hj : j < es.length) :
    Entry s eb i j (es.getD j default) := by
  have low := (h.data.1 j (by simpa using hj)).1
  have val : Val s (eb+24*j) (narrow (es.getD j default)).v := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hj,record] using low
  obtain ⟨bit,mid⟩ := h.aux j hj
  exact ⟨val.1.trans (narrow_parts _).1,val.2.1.trans (narrow_parts _).2.1,bit,mid⟩
theorem Bank.push (h : Bank s eb i tip es) (x : Extra s i es.length e)
    (hi : i < 1024) (hj : es.length < 32)
    (data : Saved t eb tip (es.map narrow ++ [narrow e]))
    (keep : ∀ q : Word, 0xa40000 ≤ q.toNat → q.toNat < 0xb40000 → t.getMem q = s.getMem q) :
    Bank t eb i tip (es++[e]) := by
  refine ⟨by simpa using data,?_⟩
  intro k hk
  by_cases a : k < es.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left a,← List.getD_eq_getElem?_getD]
    exact (h.aux k a).keep hi (by omega) keep
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  rw [show k = es.length by omega]
  simpa [List.getD_eq_getElem?_getD] using x.keep hi hj keep
theorem child (hz : z < 2^d) {side : Nat} (hs : side < 2) :
    (plan u).entry (2*(2^d+z)+side) = ent u (d+1) (2*z+side) ∧
    (plan u).capacity (2*(2^d+z)+side) = fLimit u (d+1) := by
  rw [show 2*(2^d+z)+side = 2^(d+1)+(2*z+side) by rw [pow_succ]; omega]
  have at' := at_level u (by rw [pow_succ]; omega : 2*z+side < 2^(d+1))
  exact ⟨at'.1,at'.2.2.1⟩
theorem siblings (u d z : Nat) :
    ent u (d+1) (2*z) + 24*fLimit u (d+1) ≤ ent u (d+1) (2*z+1) := by
  have step : 24*fLimit u (d+1) ≤ fEntryStep u (d+1) := by
    rw [fEntryStep,if_neg (by omega)]
    split <;> omega
  unfold ent
  rw [Nat.succ_mul (2*z)]
  omega
theorem guard_put (hc : CodeAt im pc putCode) (hp : s.pc = pc)
    (hu : 4 ≤ u) (hv : u ≤ 6) (hd : u ≤ d) (high : d < u+3) (hz : z < 2^d)
    (desc : Descriptors u s)
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (le : es.length < fLimit u (d+1)) (ld : ds.length ≤ fLimit u (d+1))
    (base : s.getReg .x18 = 0x40000)
    (low : s.getReg .x13 = nodeLo0 e.v) (upper : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = W (record tip es.length e).li)
    (right : s.getReg .x25 = W (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let a := 2^d+z
    let j := 2*a+st%2
    let j' := 2*a+(1-st%2)
    let b := (plan u).bucket a
    let eb := (plan u).entry j
    let other := (plan u).entry j'
    s.getReg .x8 = W j → s.getReg .x9 = W (stateAddr j) →
    countAt s (stateAddr j) = es.length → Bank s eb j tip es → Extra s j es.length e →
    Queues s b 1 (st%2) eb es es.length → Queues s b 1 (1-st%2) other ds ds.length →
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (36+k) (48+k) t ∧ t.pc = pc+200 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      Here t a ∧ countAt t (stateAddr j) = es.length+1 ∧
      extractWord32 (t.getMem (W (stateAddr j+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr j+24))) 1 ∧
      MemEqOutside [(stateAddr j+24,stateAddr j+32),(stateAddr a+24,stateAddr a+40),
        (eb,eb+24*(es.length+1)),(b,b+8)] s t ∧
      Bank t eb j tip (es++[e]) ∧ Queues t b 1 (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b 1 (1-st%2) other ds ds.length ∧ countAt t (stateAddr a) = countAt s (stateAddr a) ∧
      Cursor (plan u) t a (st+1) (putPairs 1 st (es++[e]) ds) := by
  intro a j j' b eb other id reg cnt save x own opp
  have bound := (width hu hv).1
  rw [show u+4 = u+3+1 by omega,pow_succ] at bound
  have la : 1 ≤ a := by unfold a; omega
  have ha : a < 2^(u+3) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show d+1 ≤ u+3 from high)
    rw [pow_succ] at this
    unfold a; omega
  have lj : 2 ≤ j := by unfold j; omega
  have hj : j < 2^(u+4) := by rw [show u+4 = u+3+1 by omega,pow_succ]; unfold j; omega
  have max : j < 1024 := by unfold j; omega
  have small := (sizes hu hv (by omega : d+1 < u+4)).2.2.2.1 (by omega)
  obtain ⟨_,be,_,me⟩ := at_level u hz
  have mod : fMod u d = 1 := by unfold fMod; split_ifs <;> omega
  have row := desc.join a la ha
  change Packed.RowAt s (stateAddr a) ((plan u).modulus (2^d+z)) b at row
  rw [me,mod] at row
  have ptr := (desc.node j (by omega) hj).2.1
  have e1 : eb = ent u (d+1) (2*z+st%2) := (child hz (by omega)).1
  have e2 : other = ent u (d+1) (2*z+(1-st%2)) := (child hz (by omega)).1
  obtain ⟨ea,el,_,_,_,_,ec,_⟩ := room hu hv (by omega : d+1 < u+4)
    (by rw [pow_succ]; omega : 2*z+st%2 < 2^(d+1))
  obtain ⟨_,ol,_,_,_,_,oc,_⟩ := room hu hv (by omega : d+1 < u+4)
    (by rw [pow_succ]; omega : 2*z+(1-st%2) < 2^(d+1))
  obtain ⟨_,_,_,ba,bl,_,_,bh⟩ := room hu hv (by omega : d < u+4) hz
  rw [mod] at bh
  change b = _ at be
  rw [← be] at ba bl bh
  rw [← e1] at ea el ec
  rw [← e2] at ol oc
  have ec := ec (by omega)
  have oc := oc (by omega)
  have sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb := by
    have p := siblings u d z
    rw [e1,e2]
    rcases (show st%2 = 0 ∨ st%2 = 1 by omega) with h|h <;> simp only [h,Nat.sub_self,
      Nat.sub_zero,Nat.add_zero] <;> omega
  have inp : PutInput s a st 1 b eb other tip (es.map narrow) ds (narrow e) := by
    refine ⟨⟨la,by omega⟩,by decide,⟨ba,by unfold MEMORY_BYTES; omega⟩,
      ⟨ea,el,by rw [List.length_map]; omega⟩,⟨ol,by omega⟩,by rwa [List.length_map],
      by rwa [List.length_map],dl,by rw [List.length_map]; omega,row,id,reg,base,
      by rwa [List.length_map],ptr,save.data,?_,opp,Or.inr rfl,(narrow_parts e).2.2,
      low.trans (narrow_parts e).1.symm,upper.trans (narrow_parts e).2.1.symm,?_,?_,?_⟩
    · rw [List.length_map]
      exact queues_one.mp own
    · rw [List.length_map]; exact left
    · rw [List.length_map]; exact right
    · rw [List.length_map]; exact tags
  obtain ⟨t,k,hk,step,pt,g,u8,u9,ct,sel,mem,data,oq,dq,ca,wait⟩ :=
    put_run hc s a st 1 b eb other tip (es.map narrow) ds (narrow e) hp inp
  simp only [List.length_map,Nat.mul_one] at ct mem oq wait
  refine ⟨t,k,hk,step,pt,g,⟨u8,u9,(g _ (by decide)).trans base⟩,ct,sel,mem,
    save.push x max (by omega) data ?_,queues_one.mp oq,dq,ca,?_⟩
  · intro q l _
    apply mem
    simp [stateAddr]; omega
  · rw [len] at wait
    have pairs : putPairs 1 st (es.map narrow ++ [narrow e]) ds = putPairs 1 st (es++[e]) ds := by
      have eq : es.map narrow ++ [narrow e] = (es++[e]).map narrow := by simp
      rw [eq,partners_one]
    rw [pairs] at wait
    exact pending_cursor wait
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
proof_archive 1930 "jVRNj9MwEL33V1jiAipCY4+dOCvtATiBOCAhcVlxsBNnW6ndVtlU8PMZJ7E9bXeht7zM83y8N3YXehGexjB8PnRB3Ilv2+dRvP20HX+GVqB6J+7uxcNKCPgD0DcgsX6D6n1EAJXyC+o7UFY1uMQqI7FVWJjSz+fmRLYG8E0Ja2hKWklYphhFQCdm500foOoJ/Vp11PcQxtPwdEPjYKBi9YytZUEdtCnmO6BJWIVxe/x/egnaoy0JW8i6kEbYhFxMtqSSL0zlK8CiC1CwyolkTAMJqYhyLKaxOYYUs5YnkggtG5GGZAhh7mge8ei2t3jvNJ/Kk0UlY3U2lWl5zCAg8tYMqd2wsEUmSJUEmdSomBoANdZnM9oaswR9bxGzWEgoCTI7YrszNRZHXrJPWh0QzuX5cfKvqJPFW6/Fw5zcQlXz/fl62h9f03YaI47dn9vhdrt/HKmnEcqR9rDfH264Bspqr4oqSKYmVTQYBw75juRLAVJjZzxXTJumSa7RJnAPJSDzF8E0JqMAHhvuoURjTTnaOmlSRyZeWlNcqwml/mQUoPHlRVEEbdOUjgzk/kDJIPkVZIloTieXZyutp4e8ywppr11RTLqiWETS8a1SwDrSPjqbOur9xV60k1n37OWlBWLPGaH09Myf0xat15Q7LwgFmPOEllVdjZtwGMJe7MLT47ihnYjVPizoXtQ6Vh763ep5HE4t1QziI+3Mdk/UL3v3GGhpxPfhcBS/N2EIVHNqk37GSkQlJhnUO1v6JxK1f0XpgE0Vmz9dchBdG38vhM3heEnQ1DD9Xgjd9vmSoXtlp/8LheS6aiRAEnQmLLeSkyra6xTiOl+xbI4RbbbgmtQyc5Zs8zNyzrM22/YX"
variable {im : Image} {s t : MachineState} {u pos i j z d n a b l r : Nat}
  {ds : List Nat} {tops : List (Node × Node)} {x y : Node}
theorem linked (hc : CodeAt im 0x5fa8 code)
    (put : CodeAt im 0x33ac putCode) (hop : CodeAt im 0x3474 hopCode)
    (disp : CodeAt im 0x4f28 dispCode) : At im :=
  ⟨CodeAt.sub hc 0 10 (by decide),CodeAt.sub hc 10 4 (by decide),
   put,hop,disp,
   CodeAt.sub hc 14 13 (by decide),CodeAt.sub hc 27 1 (by decide),
   CodeAt.sub hc 28 1 (by decide),CodeAt.sub hc 29 27 (by decide),
   CodeAt.sub hc 56 18 (by decide)⟩
shrincs_block enterB := symRun {} enterCode 0x5fa8#64 10
shrincs_block retB := symRun {} returnCode 0x5fd0#64 4
shrincs_block tipB := symRun {} tipCode 0x5fe0#64 13
shrincs_block tipJumpB := symRun {} tipJump 0x6014#64 1
shrincs_block pairCallB := symRun {} pairCall 0x6018#64 1
shrincs_block pairSubB := symRun {} pairSub 0x6088#64 18
shrincs_block pairB := symRun {} pairCode 0x1000#64 17
shrincs_block commonB := symRun {} commonCode 0x601c#64 27
proof_archive 11408 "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"
open CodeW
proof_archive 6145 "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"
variable {tip : Bool}
proof_archive 5228 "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"
variable {e : PEnt} {es other : List PEnt} {st : Nat}
proof_archive 10936 "xVpbj9vGFX7fXzEvQUmLViStvFmv4xR2YrQF7Ma1AxiBsRF4GYmUKJHLi7TeIECBAkH6VvSlj3kp0BToe9/Tf+Jf0u+cGZJDitqLG6BOYJFzOXPmXL9z6CKUSSbX4mWWBKUvg6EfSzcTVijO6jGRi0JEYimKKBXSxmSE2Uh8KsajyZTel3hf4v14Yh8J/LFcDPzeLTAXJ3gcXU5H+CPe//nvwsVgmWLQxYbRpcszNt6L4UIWL8CL9YYWPRZ5e+DssfDegXzobqXw6NXK46SYZUmyFmApXNrDyXCMFW6axu9EOFzLNd6ynXjrbWfJHAzNioT+TuazuBCW904ka7lw7XMsy6N1Kt4unmTSdRZPy/n5IzV5VGgRZckun62kTHHhEvxO+Tol3X+L15JfT/Aa5Hj9QuZ+FqVFkuWYyrVc5AWm3v/wR7HS0nP4beOIDQYmIPnDT2KqBLXByz/obzxPT8X77//KNERLUFZeuIV8EgSZWA02dlds3Wl7j7OiT667KChCgVuGW5sl6iebvMhKH5vw9vO/RbQpsgS3WMViFTJfvD1315Io4J4rQ77NgiuJbVjAC0e8JJB+FEi1hnQFBQ3dIJjR0nPhFrynnqUXh3efmrvV0Phkf2zaOuWcCclL1y9EkA83SSCNWxy+WIxrick3Vjk4tlkj/DxlqySG02Q3i+WMfrJoERbmmb2CuE5SiVe4ERT/409u7JSps3a8lZMF73/8J+0A28sE0yaPmZxHG9ns+PVM/Y8tPI+L3Ub8NymgUQG8QwlxXdGnmX291Ou81d7Caf/KLKhdro5K5Hv/c1D6AK+9xl1UkGmCAnsLlIOpyobCFdw33BxVBhfq6MrBquubLItyM09i3K2a0THo+sl9cXnuZtUrLpkPY7lZwLn7xaYFRaJrlrII60j+yagnlA8m03vNBpobXT6UHNkVyZys70w8JcZyhP5IMcAS5sHCGKxlvBd22Ig5iD67yPhOLpJN63RySW2s83IjLkQsMvH4s47wLwyf67qfUpaVuu/ixA0oWSCR4FR7KKHYCPzRBsoXtqB7DQO3cNvRI1w1nh5EfCHOVTllj4heIxy7qh7C1bDI3E1OOYxNQ9N/tBc24uRX+5mvtb9KgnpDmd5mQ2sL3dba1Bk8pEeVhsixzrRwO3noN6WbBUM6BWrsTUU9Kyo905920q5izS0SN/05mLzb4dSLCmcdVYGUdeeWl42+mjBqkRCQj40AZWuRERGeHvXNgvxwvBd86Srvv/8Lz0LWzhunvhgirZiJ0yaggvLpXmTeozHZpzE+aRFpJ8M6SKSlF0d5CL360OsTKGNtXx8bdVAI6qGA48aC4kuA6MA50Qqv8HpFKOYbmg8QNg/CIHhqK8JAF8XHFGOCGOMJWM2aKcTJwdj+eFLv7QSn+fNoHRWgbgVYR4Eq6BIhpjvLdFii6MVW+kouxPBygvNGl/OHGpPyolgWIiV7wcUGV/XQkofupYO8+GhSj0oFoNLY3UCQHDDeiWU9nfRNW0TFGt8nQpoxWtte6pX+ihjh6d/KDAgCLAAUIkiWmwJ6zM2MsiT3MyKyBo86/oLLZRVricQfSlniEbYtxkQFfNAaDO2TaK/VXNPFWOIduYN2KwMtuxmoJvv+hz+JrVg5FBUfi08YCNPTmPAWcPDrQqY5bBVErOOTwYptbnqqHra0RIeC7TD1WYvT4HTEW1laW+iQXqDn/GUmc5ltwZM1vDwVZ2fQ/EP1M+FfP048xPYW3UrM28NiHoyN9fISAcEv3iRZcDwR1rYflS+RuwiWj8XjOq52duY37WzOZPVuG/VaMh8M3spzJUKtuW1Hy80iy7iJbZBtb7xB5TioV1QpiarXVlPzrM/LLE+y2u5ZbyoCYKwsXroRIskY8cLgmxkwiUBazy6+LIsckU9YFueFVgIy7BAiHAxq2b/tSNgxXwGDHJPv9nw6mI5sp6YE/jxHeoRNWnIFCc/xBqf2ubKwKgcq6JASax7J1hMh2S1LTDCguxCJSMqiKtVQa3CEuKH8INBGUdmAORS3BxMV7FHDVKlrv+yjlEM089L3neqBSwK8VHzUQJsQpLpOBVWXIm0SscIv8GCGI9EVLEph5jZfY84oUw1LkCzb8EwdKfcAqj64dVgeux4dxULQYIZQPo+wSCowQ/HWPRSac6M+auNftnaGn+3s0kLABsoJGKckGwCdt+l5XdNafhhBWsigYQ7BnzdQLKPNCrVdIyoeNnVVwR+qWe9dDar7fmOkPoUTgHQyBiSZlva+zBWKUcA77lYAMFUSgTLzG2TA2pj1aDPZI5sossmHkm0Q38yh/zzX8WL1FGrwd0iolUjDq7olgkQMb4QSyzm4CAByyFAAu2K5hUhA46oC3RVG8zz2Es8VXiy8UM/kIVx2/iIJmAxym+EqNPxI5GkcFbNonotPH32mmFKEwoobrjVxPgJBVdAs4Q+1ii7M5lvo6j6bqomxTfWvmqBFxqux0AeXn/roDfIWHUFha8jnEI8Z8m0HzTba2TkrJ1whhsrUSXfOYueEO8ffObmMHUBYx9s5FzsnwZjr+GWmVbegOD5DMhChP6QfOif1ldewRoFVGZ/CoyxmgtoHLKeqTAcstQXBUCBOIErci9hH4ZxLJhdDU/RLZFQRQYNyrg5TMZaeChfX462RJoGzan/U6c6BVmY4v4bnPK7FTlRUvc4BSHq25lTGLT/kHGDzoQwQ1O6LIfSxkGRpho5ePHvx5auvZ0+//urZ60f7VW634AUdKpVdEVKhzKpz+5dXuDn5PxyrQnqKpIdMZUB2pC+qDbmbPH84bkdc0sJip+ND1RdsDLMznqdQkXpr2ekWEcRfOanvLLbOels14qI8nS0yKB52GCYp/dCYAI/g88isJ7eNpVdlpKZIxeZi2+akysjhDmblXDcNa7t2ngwa7CpYUnUF6Uxvx22LIXfi1ltVrsLb6oFkZ8yR97WXmv0OaNA1OydWJV/Nx2K31w6tns/uBsh31dVwZTaemTKesEXVrjgCh9o0tSc+YoNYbxtP3B3VxTWuRoGnctbeGx7qJUCc1EnoSIIbCVBOu3VgDKhuwd7QpH9wUsu9/1YOpR6wn5pOWTeRmju7vVfTNCjukv7we161HtQ+kjfSjeqmuXi0nkc5L5y5aSo3wYwDJISX2XfdqSKq2qpafiXA77MNlRAwkhcuINJGvqbcQ01H4M+8znJFktILkQQapo7+f/4m6Neu2ro8xYu5I5qKHSUp8Mg9Td32oBATNW0PvPb3MKj3my1y/SGHAMOxI363oUSUM1+B6gKDLaz5CsxxwTO69BmyELd0soKuZ/zeNDvmX0W4TFl3ayCBIZAGf6fghi6JhNigg/jiQW7r5kyNXTq9mKaNEbXbGJEChbyH8FbVBq4rqQOlZzQYn3B/7w0OoY0H16EiUuvow8n9wO5UO1HvZyckX/wVRqoGUbDmFt9ZmkInDDq1C2OoGiPVLW/jG07jL1GnYmHRE3fhkOxBfTKKTA+L6lxHPMNN62JnQQfhOgvqKwVERUFGBpfEYLxwGBRG96EVrLnqYYSZp1OPjLASRk6VHR2ao8hg2owk4YTXmozZ/vPixF+RST9VDxhUiT71uUGmWyoP5nLUNi/+IEZDVKueVY0pS08MrirA4KOIbXXaTtgsluaHmgboa6JFJiHEeeXoyo6frIlnOqSI0pf0AeLz4hLJoMjpt31H7kzC5RQderyiI48fPjS+EMAyEHjWFJvW5IFF/oalJ1T3qNW/Mi5GLZas1KbJNm1WHdBPFFw6YaHzQ9h4cQNwajMgy85Lb4b0M2d1h0WLnufgrrkz08Q6fmJWF7Bn3AEsDsZ1Odyu3L0aSq3dODaL8YpeqyACqVsU5PxJ5gP1UXe+1P6+jWpdg+qMMpo2OXymE81nG9iWyf3P/8Jelgd/KiAxyYvz2pGUl8wyWAHcQTsBbJ2t2RQEmemQo/6kDTTIrqFoERZddFvVAKEO7pycSY11HkbZCHnjki3P5W+7v7DfnozGp2aWmOw5sdETD+NOT3yqInisuuvI4u3pB2o6qyl8+1y8okT7uvhOfFvEUDcxmCTxdyBCzMY49fnQ+GJnZTScYfiVMaz7/cSOsbrTzGfWFWcZnfPq5pXGR85u2NFfEHoDj5FA9Urja8CB5lF0qJ3frAAds6cfHe7pR5RKl3XH3NDB+FjpgFtRsc0kzGmtQW6nZHb3a4CrOBVQFcmZd+spr2KRlPhKT3bCsJuv7uj21oSgwJUgO7FiJ7PrenA8Oh0cf3LvcwTKN0PfTbELK6+N0orYXqSmfxowd+PcDNAadODCVXMV3pu6IvUEI1dGFHvtI47jfNatYrkOw8f3tZGAWXBYB2MV3qU+qY1HHownRpBr9Us/qMmrLZ4+S7RbvZW4ewHXdW1fsMMrDmCl26aU23V5q4bSzcRuRe5u3eD0kLua3eD0o1OKr2x9abtXWUUbFr3ZGDnQDo7u2A6+hTAqLd+2OdwOkHwgHXewM9ztI4+da1tBRiP5CbUlDdm5d5Adq7H7T5eY6lPq0xpUvbtSHfdRZWjzC8S4GuYoWr1E9vb0Qh4icC3koXhzGPQQwLgT5AnMTpwqrlrt4ohDmlEFqcBcQ6OYKn8VZp/AgJ7qKNPb6Tvw2IRnAQSR5Uf/BQ=="
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Walk
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
proof_archive 2225 "lVZNj9s2EL3vryCQS4sNjBFJSWSAHLJ7aFokQIIN2sMiB4oi16plS5VkZH9+hhK/bBcFij2Ib+fNcDjviXJrLNmb7mW/PA6tIe/ek2d4BSp4wwR7w+hbeLUamFTGoe93LfL/Ph/Hb93oyZQBFFDZGD6a6dCbvBxA1VTgywEIRCIiqFmdkKiZ2Jh3hOA/Csg6QcQk/m2oAsBIQNZqKqiMTE2lR1shKJkoWQgbaFgZyxruWkwnmIbhYhy4L7DCswtacdBVGsdi5pvh0XQiludWFTUqyz2Po5myZAsVlTqb9ai66VH1vY8XRmAzJrU6/DhdFMDtshFdnRPqUpRNRIWQIh9RUdQoRghTURd1aLzEXCiLJFoLWqYu52WYLhVXDQMa6U3DeEIaFU2obZimWRfU5qkM8lQKeapDW+rWhZoPf6A1fQ9acmtyVU/9x6E3H8g78qmbF/LLQ7f8aTRh9Nc1w9sE/eatukLU0ns1uLFOUepgijrhRYoyjIo8V0pvhLVy1QQ/xp2hlCHelty2m9ArXdSYEaO6hYsoKBlmtsJGhqGtEKUSNGvk0u3bXB7+ey4cuOAyO7kEmR2mQCfFqG24lNykKB6NNrWHJXaKCkeytQzSXEpa0UZkfqisvGxXe5v1w3BYLXd/T1p8DcL6RS0mrLObDVG4t3CZ3VH397jP037qTnr+bejtozq1XYtFdk+0ruTus9L77mR2+378fO5V27r82fRGx8K9sXE95TuOyxSWtu/GtN84jDEhXDa4jlcJrtPV4AqFawDX6ZV3jcQ3b60bXgGMBLu78XRz3C6ojcvnQn53Tyf7bjJj32k8NqElKeTdsjdY+YhnO70sezSHm/vOo/ek4NyJMNn+bl6ms17OkyEf0D3dEbm/H9WLQfuQL9Mwkh97Mxls7p+zOaN05Kt7PvSDPswE6fDKWwEY39RCgusVa/mYEpmOSFvcp+eK00BQFwmbuLccnsmONDf4a5IRIgritkI9bigSok5IWWW65eikn5M73uJXPAUx5mlP5+aKVQE29ZfqDzsfR+bqgdtqPJkDSas3bkiaJ9O4oavZqfsRH7kkjDLh/XRTwfDgM5c//MuokfF/3ig36Ukdr2XFj47eviY6/cL4CQ=="
variable {im : Image} {s t : MachineState} {u pos i j z d n a b l r k st : Nat}
  {ds : List Nat} {tops : List (Node × Node)} {x y : Node}
  {p : Nat × Nat} {q : List (Nat × Nat)}
theorem linked (hc : CodeAt im 0x4d80 code) (hh : HashBlocks im 0x3238)
    (ht : CodeAt im 0x500c [0x00c0106f#32]) (hps : CodeAt im 0x6088 Walk.pairSub) : At im :=
  ⟨⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
    CodeAt.sub hc 40 4 (by decide),CodeAt.sub hc 44 3 (by decide),CodeAt.sub hc 47 2 (by decide),
    CodeAt.sub hc 49 14 (by decide),CodeAt.sub hc 63 1 (by decide),CodeAt.sub hc 64 2 (by decide)⟩,
   CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
   CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 1 (by decide), hps, CodeAt.sub hc 73 8 (by decide),CodeAt.sub hc 81 8 (by decide),
   hh,
   CodeAt.sub hc 89 1 (by decide),
   (by
     have h : (code.drop 25).take 15 = ShrincsGolfCandidate.S2769.Machine.hlpMuladd := rfl
     have hc' := CodeAt.sub hc 25 15 (by decide)
     rw [h] at hc'
     convert hc' using 2
     decide), ht⟩
shrincs_block heightB := symRun {} heightCode 0x4da8#64 2
shrincs_block tipB := symRun {} jumpTip 0x4db0#64 1
shrincs_block rootB := symRun {} rootCode 0x4e88#64 2
shrincs_block testB := symRun {} testCode 0x4e90#64 3
shrincs_block upperB := symRun {} upperCode 0x4e9c#64 1
shrincs_block pairCallB := symRun {} pairCall 0x4ea0#64 1
shrincs_block merkleB := symRun {} merkleCode 0x4db4#64 12
shrincs_block ownerB := symRun {} ownerCode 0x4ea4#64 8
shrincs_block storeB := symRun {} storeCode 0x4ec4#64 8
shrincs_block askJumpB := symRun {} askJump 0x4ee4#64 1
shrincs_block trampB := symRun {} [0x00c0106f#32] 0x500c#64 1
proof_archive 11772 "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"
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
proof_archive 26733 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}
def address (f : Nat → Nat) (base i : Nat) :=
  rowBase f base i.log2 + (i-2^i.log2)*f i.log2
theorem ordered (f : Nat → Nat) (base : Nat) (il : 1 ≤ i) (lt : i < j) :
    address f base i + f i.log2 ≤ address f base j := by
  have bound := Nat.lt_log2_self (n := i)
  rw [pow_succ] at bound
  have lo := Nat.log2_self_le (by omega : i ≠ 0)
  have hi := Nat.log2_self_le (by omega : j ≠ 0)
  have lg : i.log2 ≤ j.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  unfold address
  rw [Nat.add_assoc,← Nat.succ_mul]
  rcases lg.eq_or_lt with h|h
  · rw [h] at lo ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i-2^j.log2+1 ≤ j-2^j.log2)) _
  have mono : Monotone (rowBase f base) :=
    monotone_nat_of_le_succ fun x => by rw [rowBase]; omega
  have c := mono (show i.log2+1 ≤ j.log2 from h)
  rw [rowBase] at c
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i-2^i.log2+1 ≤ 2^i.log2)) _)
    (le_trans c (Nat.le_add_right _ _))
theorem entry_order (il : 2 ≤ i) (lt : i < j) :
    (plan u).entry i + 24*(plan u).capacity i ≤ (plan u).entry j := by
  have h := ordered (fEntryStep u) 0x700000 (by omega : 1 ≤ i) lt
  have nz : i.log2 ≠ 0 := by
    have := Nat.lt_log2_self (n := i)
    intro eq; rw [eq] at this; omega
  have le : 24*fLimit u i.log2 ≤ fEntryStep u i.log2 := by
    rw [fEntryStep,if_neg nz]; split <;> omega
  exact le_trans (Nat.add_le_add_left le _) h
theorem bucket_order (il : 1 ≤ i) (lt : i < j) :
    (plan u).bucket i + 8*(plan u).modulus i ≤ (plan u).bucket j := by
  have le : 8*fMod u i.log2 ≤ fBucketStep u i.log2 := by
    unfold fBucketStep; omega
  exact le_trans (Nat.add_le_add_left le _) (ordered (fBucketStep u) 0x9e0000 il lt)
theorem bucket (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3)) :
    let b := (plan u).bucket i
    b%8 = 0 ∧ 0x9e0000 ≤ b ∧ b+8*(plan u).modulus i ≤ 0xa40000 := by
  obtain ⟨hd,hz,_⟩ := index il ih
  have h := (room hu hv (by omega : i.log2 < u+4) hz).2.2.2
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩
structure Kept (u : Nat) (s t : MachineState) (i : Nat) : Prop where
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)
  data : Eqr s t ((plan u).entry i) ((plan u).entry i+24*(plan u).capacity i)
  aux : Eqr s t (Guard.slot i 0) (Guard.slot i 0+1024)
structure Same (u : Nat) (s t : MachineState) (i : Nat) : Prop where
  sel : extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
    extractWord32 (s.getMem (W (stateAddr i+24))) 1
  head : t.getMem (W (stateAddr i+32)) = s.getMem (W (stateAddr i+32))
  buf : Eqr s t ((plan u).bucket i) ((plan u).bucket i+8*(plan u).modulus i)
  kids : ∀ j, 2*i ≤ j → j ≤ 2*i+1 → Kept u s t j
def Far (u : Nat) (s t : MachineState) (i : Nat) :=
  ∀ j, 1 ≤ j → j < 2^(u+3) → ¬ Sub i j → Same u s t j
def Under (u : Nat) (s t : MachineState) (i : Nat) :=
  ∀ j, Sub i j → j < 2^(u+3) → Same u s t j
theorem Same.trans (h : Same u s t i) (g : Same u t v i) : Same u s v i :=
  ⟨g.sel.trans h.sel,g.head.trans h.head,fun a l r => (g.buf a l r).trans (h.buf a l r),
    fun j l r => ⟨(g.kids j l r).cnt.trans (h.kids j l r).cnt,
      fun a b c => ((g.kids j l r).data a b c).trans ((h.kids j l r).data a b c),
      fun a b c => ((g.kids j l r).aux a b c).trans ((h.kids j l r).aux a b c)⟩⟩
theorem Same.of_eq (h : ∀ a, t.getMem a = s.getMem a) : Same u s t i :=
  ⟨by rw [h],h _,fun _ _ _ => h _,fun _ _ _ =>
    ⟨by unfold countAt; rw [h],fun _ _ _ => h _,fun _ _ _ => h _⟩⟩
theorem Far.trans (h : Far u s t i) (g : Far u t v i) : Far u s v i :=
  fun j l r b => (h j l r b).trans (g j l r b)
theorem Far.up (h : Far u s t (2*i+a)) (ha : a < 2) : Far u s t i :=
  fun j l r b => h j l r (fun sub => b (sub.upZ ha))
theorem Kept.list (h : Kept u s t i) (src : ListAt s u i tip es)
    (le : es.length ≤ (plan u).capacity i) (small : u < i.log2 → (plan u).capacity i ≤ 32) :
    ListAt t u i tip es := by
  unfold ListAt at *
  split at src <;> rename_i cond
  · rw [if_pos cond]
    refine ⟨(payload_of_mem h.data).entries (by simpa using le) src.data,?_⟩
    intro j hj
    have := small cond
    have eq (a : Nat) (ha : a ≤ 24) : t.getMem (W (Guard.slot i j+a)) =
        s.getMem (W (Guard.slot i j+a)) := h.aux _ (by unfold Guard.slot; omega) (by unfold Guard.slot; omega)
    have x := src.aux j hj
    refine ⟨(eq 24 (by decide)).trans x.bit,(eq 0 (by decide)).trans x.mid.1,?_,?_⟩
    · rw [← x.mid.2.1,W,bv_ofNat_add _ 8]; exact eq 8 (by decide)
    · rw [← x.mid.2.2,W,bv_ofNat_add _ 16]; exact eq 16 (by decide)
  · rw [if_neg cond]
    exact (payload_of_mem h.data).entries (by simpa using le) src
theorem Same.cursor {L R : PSt} (g : Same u s t i)
    (lc : L.es.length ≤ (plan u).capacity (2*i)) (rc : R.es.length ≤ (plan u).capacity (2*i+1))
    (valid : ∀ p ∈ q, p.1 < L.es.length ∧ p.2 < R.es.length)
    (cur : Cursor (plan u) s i st q) : Cursor (plan u) t i st q := by
  have un : Unchanged (plan u).top s t i :=
    ⟨g.sel,g.head,g.buf,fun j l r => ⟨(g.kids j l r).cnt,(g.kids j l r).data⟩⟩
  exact un.cursor lc rc valid cur
theorem queues_move {L R : PSt} (kids : ∀ j, 2*i ≤ j → j ≤ 2*i+1 → Kept u s t j)
    (buf : Eqr s t ((plan u).bucket i) ((plan u).bucket i+8*(plan u).modulus i)) (hu : 4 ≤ u) (hv : u ≤ 6)
    (il : 1 ≤ i) (ih : i < 2^(u+3)) (hm : m = (plan u).modulus i)
    (lc : L.es.length ≤ (plan u).capacity (2*i)) (rc : R.es.length ≤ (plan u).capacity (2*i+1))
    (ch : Children (plan u) s i m L R) : Children (plan u) t i m L R := by
  subst m
  obtain ⟨ba,bl,bh⟩ := bucket hu hv il ih
  have l := slab hu hv (by omega : 2 ≤ 2*i) (by rw [pow_succ]; omega)
  have r := slab hu hv (by omega : 2 ≤ 2*i+1) (by rw [pow_succ]; omega)
  have : MEMORY_BYTES = 2^24 := rfl
  refine ⟨ch.1.stage ba (by omega) (by decide) (by omega) ?_,
          ch.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (kids _ le_rfl (by omega)).data a a1 (by omega)
    · exact buf a a1 a2
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (kids _ (by omega) le_rfl).data a a1 (by omega)
    · exact buf a a1 a2
theorem loc (il : 1 ≤ i) (lg : i.log2 = d) (hd : d ≤ u+3) : i < 2^(u+4) :=
  (Nat.log2_lt (by omega)).mp (by omega)
theorem StateAt.move {tr : Tr} {x : PSt} (h : StateAt u s tr i x)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 tr)
    (ev : Even tr x) (ix : Indexed x) (keep : Kept u s t i) (sub : Under u s t i) :
    StateAt u t tr i x := by
  induction tr generalizing i x with
  | tip n =>
    cases x with
    | join => exact h.elim
    | tip es =>
      have sz := sizes hu hv (by have := depth shape; omega : i.log2 < u+4)
      exact ⟨keep.cnt.trans h.1,keep.list h.2 (h.recorded shape ev rfl).2.1 sz.2.2.2.1⟩
  | join m n l r hl hr =>
    cases x with
    | tip => exact h.elim
    | join es L R st q =>
      have sz := sizes hu hv (by have := depth shape; omega : i.log2 < u+4)
      have cnt := (h.recorded shape ev rfl).2.1
      have sl : Describes u (2*i).log2 l := by
        rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
      have sr : Describes u (2*i+1).log2 r := by
        rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
      have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
      obtain ⟨ct,sv,cur,ch,al,ar⟩ := h
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := ix
      have lc := (al.recorded sl el rfl).2.1
      have rc := (ar.recorded sr er rfl).2.1
      have g := sub i (Sub.reflZ i) ih
      exact ⟨keep.cnt.trans ct,keep.list sv cnt sz.2.2.2.1,g.cursor lc rc ok cur,
        queues_move g.kids g.buf hu hv il ih shape.1 lc rc ch,
        hl al (by omega) sl el xl (g.kids _ le_rfl (by omega))
          (fun j b => sub j (b.upZ (e := 0) (by decide))),
        hr ar (by omega) sr er xr (g.kids _ (by omega) le_rfl)
          (fun j b => sub j (b.upZ (e := 1) (by decide)))⟩
theorem StateAt.push {tr : Tr} {x : PSt} (h : StateAt u s tr i x)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 tr)
    (ev : Even tr x) (ix : Indexed x) (sub : Under u s t i)
    (cnt : countAt t (stateAddr i) = x.es.length+1)
    (save : ListAt t u i (isLeaf tr) (x.es++[e])) : StateAt u t tr i (Z.push e x) := by
  cases tr with
  | tip n =>
    cases x with
    | join => exact h.elim
    | tip es => exact ⟨by simpa [PSt.es] using cnt,save⟩
  | join m n l r =>
    cases x with
    | tip => exact h.elim
    | join es L R st q =>
      have sl : Describes u (2*i).log2 l := by
        rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
      have sr : Describes u (2*i+1).log2 r := by
        rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
      have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
      obtain ⟨_,_,cur,ch,al,ar⟩ := h
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := ix
      have lc := (al.recorded sl el rfl).2.1
      have rc := (ar.recorded sr er rfl).2.1
      have g := sub i (Sub.reflZ i) ih
      exact ⟨by simpa [PSt.es] using cnt,save,g.cursor lc rc ok cur,
        queues_move g.kids g.buf hu hv il ih shape.1 lc rc ch,
        al.move hu hv (by omega) sl el xl (g.kids _ le_rfl (by omega))
          (fun j b => sub j (b.upZ (e := 0) (by decide))),
        ar.move hu hv (by omega) sr er xr (g.kids _ (by omega) le_rfl)
          (fun j b => sub j (b.upZ (e := 1) (by decide)))⟩
theorem Kept.of_eq (h : ∀ a, t.getMem a = s.getMem a) : Kept u s t i :=
  ⟨by unfold countAt; rw [h],fun _ _ _ => h _,fun _ _ _ => h _⟩
theorem Far.keep (h : Far u s t i) (il : 2 ≤ i) (ih : i < 2^(u+4)) : Kept u s t i := by
  rw [pow_succ] at ih
  exact (h (i/2) (by omega) (by omega) (fun b => by have := b.geZ; omega)).kids i
    (by omega) (by omega)
theorem Taken.keep (h : Taken s t u i st p q) (hi : i < 1024)
    (hu : 4 ≤ u) (hv : u ≤ 6) :
    (∀ j, 2 ≤ j → j < 2^(u+4) → Kept u s t j) ∧
    (∀ j, 1 ≤ j → j < 2^(u+3) → Eqr s t ((plan u).bucket j)
      ((plan u).bucket j+8*(plan u).modulus j)) ∧
    (∀ j, 1 ≤ j → j < 2^(u+3) → i ≠ j → Same u s t j) := by
  have eq (a : Nat) (ha : a < 2^64) (safe : a < stateAddr i+32 ∨ stateAddr i+40 ≤ a) :
      t.getMem (W a) = s.getMem (W a) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt ha]
    simpa using safe
  have lim := (width hu hv).1
  have kids (j : Nat) (jl : 2 ≤ j) (jh : j < 2^(u+4)) : Kept u s t j := by
    obtain ⟨_,lb,ub,_⟩ := slab hu hv jl jh
    refine ⟨?_,fun a l r => eq a (by omega) (by unfold stateAddr; omega),
      fun a l r => eq a (by unfold Guard.slot at *; omega) (by unfold Guard.slot stateAddr at *; omega)⟩
    unfold countAt
    rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  have buckets (j : Nat) (jl : 1 ≤ j) (jh : j < 2^(u+3)) :
      Eqr s t ((plan u).bucket j) ((plan u).bucket j+8*(plan u).modulus j) := by
    obtain ⟨_,lb,ub⟩ := bucket hu hv jl jh
    exact fun a l r => eq a (by omega) (by unfold stateAddr; omega)
  refine ⟨kids,buckets,?_⟩
  intro j jl jh ne
  rw [pow_succ] at lim
  refine ⟨?_,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),buckets j jl jh,
    fun k l r => kids k (by omega) (by rw [pow_succ]; omega)⟩
  rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
theorem Taken.tree {L R : PSt} (h : Taken s t u i st p q)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 (.join m n l r))
    (src : StateAt u s (.join m n l r) i (.join es L R st (p::q)))
    (ev : Even (.join m n l r) (.join es L R st (p::q)))
    (ix : Indexed (.join es L R st (p::q))) (root : i = 1 → es = []) :
    Far u s t i ∧ StateAt u t (.join m n l r) i (.join es L R st q) := by
  have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  obtain ⟨kids,buf,far⟩ := h.keep (by omega) hu hv
  have keep : Kept u s t i ∨ i = 1 := by
    by_cases g : i = 1
    · exact .inr g
    exact .inl (kids i (by omega) (by rw [pow_succ]; omega))
  have sl : Describes u (2*i).log2 l := by
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
  have sr : Describes u (2*i+1).log2 r := by
    rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
  have le := (src.recorded shape ev rfl).2.1
  obtain ⟨ct,sv,_,ch,al,ar⟩ := src
  obtain ⟨_,_,_,el,er⟩ := ev
  obtain ⟨_,_,xl,xr⟩ := ix
  have lc := (al.recorded sl el rfl).2.1
  have rc := (ar.recorded sr er rfl).2.1
  have kg (j : Nat) (a : 2*i ≤ j) (b : j ≤ 2*i+1) := kids j (by omega) (by rw [pow_succ]; omega)
  have down (j : Nat) (gt : i < j) : Under u s t j := by
    intro k sub kh
    have := sub.geZ
    exact far k (by omega) kh (by omega)
  refine ⟨fun j lo hi ns => far j lo hi (by rintro rfl; exact ns (Sub.reflZ _)),?_,?_,h.tail,queues_move kg (buf i il ih) hu hv il ih shape.1 lc rc ch,
    al.move hu hv (by omega) sl el xl (kg _ le_rfl (by omega)) (down _ (by omega)),
    ar.move hu hv (by omega) sr er xr (kg _ (by omega) le_rfl) (down _ (by omega))⟩
  · unfold countAt at *
    rw [← ct]
    have eq : t.getMem (W (stateAddr i+24)) = s.getMem (W (stateAddr i+24)) := by
      apply h.mem; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]; simp
    rw [eq]
  · rcases keep with g|g
    · exact g.list sv le (sizes hu hv (by have := depth shape; omega : i.log2 < u+4)).2.2.2.1
    · subst i; simp [root rfl,ListAt,show Nat.log2 1 = 0 by decide,Saved,Entries,EntsAt]
def writesAt (u i j : Nat) :=
  [gBuf,(Guard.slot j 0,Guard.slot j 0+1024),
    (stateAddr j+24,stateAddr j+32),(stateAddr i+24,stateAddr i+40),
    ((plan u).entry j,(plan u).entry j+24*(plan u).capacity j),
    ((plan u).bucket i,(plan u).bucket i+8*(plan u).modulus i)]
structure Published (u : Nat) (s t : MachineState) (i j : Nat) : Prop where
  frame : Frame s t
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)
  sel : extractWord32 (t.getMem (W (stateAddr j+24))) 1 =
    extractWord32 (s.getMem (W (stateAddr j+24))) 1
  mem : MemEqOutside (writesAt u i j) s t
theorem Published.away (h : Published u s t i j)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3))
    (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) :
    (∀ a, 2 ≤ a → a < 2^(u+4) → a ≠ j → Kept u s t a) ∧
    (∀ a, 1 ≤ a → a < 2^(u+3) → a ≠ i → Same u s t a) := by
  have lim := (width hu hv).1
  have jb : j < 2^(u+4) := by rw [pow_succ]; omega
  obtain ⟨_,lb,ub,_⟩ := slab hu hv (by omega : 2 ≤ j) jb
  obtain ⟨_,lo,up⟩ := bucket hu hv il ih
  have sl : 0xa40000 ≤ Guard.slot j 0 := by unfold Guard.slot; omega
  have sh : Guard.slot j 0+1024 ≤ 0xb40000 := by unfold Guard.slot; omega
  have row (x : Nat) (xl : 0x40000 ≤ x) (xh : x < 0x50000)
      (sj : x < stateAddr j+24 ∨ stateAddr j+32 ≤ x)
      (si : x < stateAddr i+24 ∨ stateAddr i+40 ≤ x) :
      t.getMem (W x) = s.getMem (W x) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [writesAt,gBuf]; omega
  have kids (a : Nat) (al : 2 ≤ a) (ah : a < 2^(u+4)) (ne : a ≠ j) : Kept u s t a := by
    obtain ⟨_,la,ua,_⟩ := slab hu hv al ah
    have sep : (plan u).entry a+24*(plan u).capacity a ≤ (plan u).entry j ∨
        (plan u).entry j+24*(plan u).capacity j ≤ (plan u).entry a := by
      rcases lt_or_gt_of_ne ne with g|g
      · exact .inl (entry_order al g)
      · exact .inr (entry_order (by omega) g)
    refine ⟨?_,?_,?_⟩
    · by_cases eq : a = i
      · subst a; exact h.cnt
      unfold countAt
      rw [row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
    · intro x l r
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [writesAt,gBuf,stateAddr]; omega
    · intro x l r
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by unfold Guard.slot at *; omega)]
      simp [writesAt,gBuf,stateAddr]; unfold Guard.slot at *; omega
  refine ⟨kids,?_⟩
  intro a al ah ne
  obtain ⟨_,la,ua⟩ := bucket hu hv al ah
  have sep : (plan u).bucket a+8*(plan u).modulus a ≤ (plan u).bucket i ∨
      (plan u).bucket i+8*(plan u).modulus i ≤ (plan u).bucket a := by
    rcases lt_or_gt_of_ne ne with g|g
    · exact .inl (bucket_order al g)
    · exact .inr (bucket_order il g)
  rw [pow_succ] at lim
  refine ⟨?_,?_,?_,fun b l r => kids b (by omega) (by rw [pow_succ]; omega) (by omega)⟩
  · by_cases eq : a = j
    · subst a; exact h.sel
    rw [row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  · exact row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  · intro x l r
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [writesAt,gBuf,stateAddr]; omega
theorem Published.preserve (h : Published u s t i j)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3))
    (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) :
    Far u s t i ∧ (∀ a, i < a → Under u s t a) ∧
    (∀ a, 2*i ≤ a → a ≤ 2*i+1 → a ≠ j → Kept u s t a) := by
  obtain ⟨kids,other⟩ := h.away hu hv il ih jl jh
  exact ⟨fun a l r ns => other a l r (by rintro rfl; exact ns (Sub.reflZ _)),
    fun a gt b sub hi => other b (by have := sub.geZ; omega) hi (by have := sub.geZ; omega),
    fun a l r => kids a (by omega) (by rw [pow_succ]; omega)⟩
variable {im : Image} {other : List PEnt}
proof_archive 6897 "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"
variable {A B : PSt} {h : HalfP}
proof_archive 7022 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}
variable {im : Image} {pos tree lf fee fuel : Nat} {tops : List (Node × Node)} {ds : List Nat}
  {A B : PSt} {h : HalfP} {tr : Tr}
theorem high_from {first : Nat} (fl : 1 ≤ first) (fh : first ≤ 2) (hu : 4 ≤ u) (hv : u ≤ 6)
    (mem : ∀ a : Nat, 0x40000+64*first ≤ a → a < 0xb40000 → t.getMem (W a) = s.getMem (W a)) :
    (∀ i, 2 ≤ i → i < 2^(u+4) → Kept u s t i) ∧
    (∀ i, first ≤ i → i < 2^(u+3) → Same u s t i) := by
  have lim := (width hu hv).1
  have data (i : Nat) (il : 2 ≤ i) (ih : i < 2^(u+4)) : Kept u s t i := by
    obtain ⟨_,lb,ub,_⟩ := slab hu hv il ih
    refine ⟨?_,fun a l r => mem a (by omega) (by omega),fun a l r =>
      mem a (by unfold Guard.slot at l; omega) (by unfold Guard.slot at r; omega)⟩
    unfold countAt
    rw [mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  refine ⟨data,?_⟩
  intro i il ih
  rw [pow_succ] at lim
  obtain ⟨_,lo,hi⟩ := bucket hu hv (by omega : 1 ≤ i) ih
  refine ⟨?_,mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),
    fun a l r => mem a (by omega) (by omega),
    fun j l r => data j (by omega) (by rw [pow_succ]; omega)⟩
  rw [mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
theorem high_same (hu : 4 ≤ u) (hv : u ≤ 6)
    (mem : ∀ a : Nat, 0x40000 ≤ a → a < 0xb40000 → t.getMem (W a) = s.getMem (W a)) :
    (∀ i, 2 ≤ i → i < 2^(u+4) → Kept u s t i) ∧
    (∀ i, 1 ≤ i → i < 2^(u+3) → Same u s t i) := by
  exact high_from (first := 1) le_rfl (by decide) hu hv (fun a l r => mem a (by omega) r)
theorem Taken.travel (h : Taken s t u i st p q) (hi : i < 1024) (far : Far u s t i) :
    Travel u s t i := by
  refine ⟨h.frame hi,far,?_⟩
  have eq : t.getMem (W (stateAddr 1+24)) = s.getMem (W (stateAddr 1+24)) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by decide)]
    simp [stateAddr]; omega
  unfold countAt; rw [eq]
def feeAt (k : Nat) :=
  if k = 0 then 399 else if k ≤ 2 then 108+37*CodeW.cap 0 (2-k) else 51
def Arrived (u i : Nat) (tr : Tr) (x : PSt) (s t : MachineState) (e : PEnt) :=
  ∃ w, Travel u s w i ∧ StateAt u w tr i x ∧ Here w i ∧ Staged u w t i (isLeaf tr) x.es.length e
theorem upper (env : Walk.Env s u pos tops ds) (il : 2 ≤ i)
    (shape : Describes u i.log2 (.join m n l r)) (low : i.log2 ≤ u)
    (at' : StateAt u s (.join m n l r) i A) (ev : Even (.join m n l r) A) (ix : Indexed A)
    (here : Here s i) (h : ResultAt s t p e) : Arrived u i (.join m n l r) A s t e := by
  have eq (a : Nat) (l : 0x40000 ≤ a) (r : a < 0xb40000) : t.getMem (W a) = s.getMem (W a) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [gBuf]; omega
  obtain ⟨kids,same⟩ := high_same env.lo env.hi eq
  have trip : Travel u s t i := ⟨h.frame,fun j l r _ => same j l r,
    by unfold countAt; rw [eq _ (by decide) (by decide)]⟩
  refine ⟨t,trip,at'.move env.lo env.hi (by omega) shape ev ix
    (kids i il (loc (by omega) rfl (depth shape)))
    (fun j sub => same j (by have := sub.geZ; omega)),here.keep h.regs (by decide),?_⟩
  rw [Staged,if_neg (by omega)]
  exact ⟨rfl,rfl,h.pc,h.ready _⟩
abbrev context (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (tree lf : Nat) :=
  upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf
theorem join_entry (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (env : Walk.Env s u pos tops ds) (il : 2 ≤ i) (shape : Describes u i.log2 (.join m n l r))
    (ix : i = 2^i.log2+z) (hz : z < 2^i.log2)
    (pc : s.pc = 0x4d80) (here : Here s i)
    (data : StateAt u s (.join m n l r) i (.join es A B st (p::q)))
    (ev : Even (.join m n l r) (.join es A B st (p::q)))
    (refs : Indexed (.join es A B st (p::q))) (room : es.length < n) :
    let k := u+3-i.log2
    Amt im s (askP (context u pos tops ds tree lf) k z A B p) (32+feeAt k) fun t e _ b =>
      b = ftsWeight k ∧ e.li = p.1 ∧ e.ri = p.2 ∧
      Arrived u i (.join m n l r) (.join es A B st q) s t e := by
  intro k
  have depthL := depth shape.2.2.1
  have il' : 1 ≤ i := by omega
  have dl : 1 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr il
  obtain ⟨v,c,fee,step,pv,ht,taken⟩ := dispatch hc env pc shape hz ix here data ev refs
  obtain ⟨far,after⟩ := taken.tree env.lo env.hi il' shape data ev refs (by omega)
  have trip := taken.travel (by have := (env.at_node (by omega : i.log2 < u+4) hz).2.1; omega) far
  have env' := trip.frame.env env
  have hL := after.2.2.2.2.1.recorded shape.2.2.1 ev.2.2.2.1 (Z.log2_kid (e := 0) il' (by decide))
  have hR := after.2.2.2.2.2.recorded shape.2.2.2 ev.2.2.2.2 (Z.log2_kid il' (by decide))
  have valid := refs.1 p List.mem_cons_self
  refine Amt.steps (k1 := 32) step fee fee ?_
  by_cases high : i.log2 ≤ u
  · have run := children hc env' dl high hz hL.2.1 hR.2.1 valid hL.2.2 hR.2.2 ix taken.here pv
      (ht (by omega)) taken.left taken.right taken.addrL taken.addrR tree lf
    refine run.mono (by unfold feeAt k; split_ifs <;> omega) ?_
    rintro t e _ b _ ⟨hb,res⟩
    have idx : Indexed (.join es A B st q) := ⟨fun g hg => refs.1 g (List.mem_cons_of_mem _ hg),refs.2⟩
    obtain ⟨w,move,at',here',stage⟩ := upper env' il shape high after ⟨ev.1,ev.2⟩ idx taken.here res
    exact ⟨hb,res.left,res.right,w,trip.trans move,at',here',stage⟩
  · have gl : u < (2*i).log2 := by
      have := Z.log2_kid (e := 0) il' (by decide); simp at this; omega
    have gr : u < (2*i+1).log2 := by rw [Z.log2_kid il' (by decide)]; omega
    obtain ⟨_,bl,ls⟩ := hL
    obtain ⟨_,br,rs⟩ := hR
    rw [ListAt,if_pos gl] at ls
    rw [ListAt,if_pos gr] at rs
    rw [target,if_neg (by omega),if_pos (by omega)] at pv
    let a := i.log2-(u+1)
    have ha : a < 2 := by unfold a; omega
    have deq : u+a+1 = i.log2 := by unfold a; omega
    have keq : 2-a = k := by unfold a k; omega
    change A.es.length ≤ fLimit u (2*i).log2 at bl
    change B.es.length ≤ fLimit u (2*i+1).log2 at br
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il' (by decide)] at bl
    rw [Z.log2_kid il' (by decide)] at br
    have gen := env'.join (L := A) (R := B) (tl := isLeaf l) (tr := isLeaf r) (j := es.length) hw blocks pv ha
      (by rw [deq]; exact hz : z < 2^(u+a+1)) taken.left taken.right valid.1 valid.2
      (by rw [deq]; exact bl) (by rw [deq]; exact br) (by rw [deq,← shape.2.1]; exact room) tree lf
    rw [deq,← ix,keq] at gen
    have run := gen taken.here after.1 taken.addrL taken.addrR ls rs
    have good := Guard.path_ask (k := k) (p := p) (i := z) (l := A) (r := B)
      (Guard.up (finishes pos tops ds) (u+3) 0 tree lf)
    refine (Wk.Amt.inv run good).mono ?_ ?_
    · have ka : 2-k = a := by omega
      rw [feeAt,if_neg (by omega),if_pos (by omega),ka]
    · rintro t e _ b _ ⟨⟨hb,res⟩,_,left,right⟩
      refine ⟨hb,left,right,v,trip,after,taken.here,?_⟩
      rw [Staged,if_pos (by omega)]; exact res
def paid (w : Nat → Nat) : Nat → PSt → Nat
  | k, .tip es => es.length*w k
  | k, .join es x y _ _ => es.length*w k + paid w (k-1) x + paid w (k-1) y
def price (k : Nat) := 192 + 64 * ftsWeight k
theorem paid_le {w : Nat → Nat} (h : Even tr A) : paid w k A ≤ tr.lazyAt w k := by
  induction tr generalizing k A with
  | tip =>
    cases A with
    | tip => exact Nat.mul_le_mul_right _ h
    | join => exact h.elim
  | join _ _ l r hl hr =>
    cases A with
    | tip => exact h.elim
    | join => exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
        (hl h.2.2.2.1)) (hr h.2.2.2.2)
theorem paid_init (w : Nat → Nat) (k : Nat) (tr : Tr) : paid w k (PSt.init tr) = 0 := by
  induction tr generalizing k <;> simp [PSt.init,paid, *]
theorem price_eq (tr : Tr) (k : Nat) : tr.lazyAt price k =
    192*Z.most tr + 64*tr.lazyAt ftsWeight k := by
  induction tr generalizing k with
  | tip => simp [Tr.lazyAt,price,Z.most]; ring
  | join m n l r hl hr =>
    simp only [Tr.lazyAt,hl,hr,Z.most]
    unfold price; ring
def remaining (k : Nat) (tr : Tr) (A : PSt) := tr.lazyAt price k - paid price k A
theorem remaining_join (lt : es.length < n) (el : Even l A) (er : Even r B) :
    price k + (remaining (k-1) l A + remaining (k-1) r B) ≤
      remaining k (.join m n l r) (.join es A B st q) := by
  have le := Nat.mul_le_mul_right (price k) (show es.length+1 ≤ n from lt)
  rw [Nat.succ_mul] at le
  have := paid_le (w := price) (k := k-1) el
  have := paid_le (w := price) (k := k-1) er
  unfold remaining
  rw [Tr.lazyAt,paid]
  omega
structure Site (u i k z : Nat) (tr : Tr) : Prop where
  shape : Describes u i.log2 tr
  lo : 1 ≤ i
  ht : k = u+3-i.log2
  ix : i = 2^i.log2+z
  bound : z < 2^i.log2
theorem Site.kids (site : Site u i k z (.join m n l r)) :
    Site u (2*i) (k-1) (2*z) l ∧ Site u (2*i+1) (k-1) (2*z+1) r := by
  obtain ⟨shape,il,hk,ii,hz⟩ := site
  have ll : (2*i).log2 = i.log2+1 := Z.log2_kid (e := 0) il (by decide)
  have lr := Z.log2_kid (e := 1) il (by decide)
  constructor
  · constructor <;> first | rw [ll]; exact shape.2.2.1 | rw [ll,pow_succ]; omega | rw [ll]; omega | omega
  · constructor <;> first | rw [lr]; exact shape.2.2.2 | rw [lr,pow_succ]; omega | rw [lr]; omega | omega
theorem Site.cap (site : Site u i k z tr) : (plan u).capacity i = tr.cap := by
  cases tr <;> exact site.shape.2.1.symm
theorem Site.limit (site : Site u i k z (.join m n l r)) : i < 2^(u+3) :=
  (Nat.log2_lt (by have := site.lo; omega)).mp (depth site.shape.2.2.1)
theorem Site.small (site : Site u i k z tr) (hv : u ≤ 6) : k < 10 := by
  have := site.ht; omega
def NextResult (u i k : Nat) (tr : Tr) (A : PSt) (s t : MachineState) (y : Bool × PSt)
    (fee blocks : Nat) :=
  Even tr y.2 ∧ Indexed y.2 ∧ blocks + paid ftsWeight k A = paid ftsWeight k y.2 ∧
  if y.1 then fee+77+paid price k A ≤ paid price k y.2 ∧
    ∃ B e, y.2 = Z.push e B ∧ B.es = A.es ∧ Even tr B ∧ Indexed B ∧ Arrived u i tr B s t e
  else fee+paid price k A ≤ paid price k y.2+Z.fz tr ∧
    t.pc = 0x4fc0 ∧ y.2.es = A.es ∧ Travel u s t i ∧ StateAt u t tr i y.2
def Next (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf i k z : Nat) (tr : Tr) : Prop :=
  ∀ {s : MachineState} {A : PSt}, Walk.Env s u pos tops ds →
    s.pc = (if k = 0 then 0x5fe0 else 0x4d80) → Here s i → s.getReg .x6 = W A.es.length →
    StateAt u s tr i A → Even tr A → Indexed A → A.es.length < tr.cap →
    Amt im s (nextP (context u pos tops ds tree lf) tr k z A) (remaining k tr A + Z.fz tr)
      (NextResult u i k tr A s)
def amount (w : Nat → Nat) (k : Nat) (a : HalfP) := paid w (k-1) a.l + paid w (k-1) a.r
def FillResult (u m n : Nat) (l r : Tr) (i k : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) (t : MachineState) (y : Bool × HalfP) (fee blocks : Nat) :=
  Travel u s t i ∧ Live u m n l r i es t y.2 ∧
  blocks + amount ftsWeight k a = amount ftsWeight k y.2 ∧
  if y.1 then fee+amount price k a ≤ amount price k y.2 ∧
    t.pc = 0x4d80 ∧ y.2.q ≠ [] ∧ Here t i
  else fee+amount price k a ≤ amount price k y.2+13+max (Z.fz l) (Z.fz r) ∧
    t.pc = 0x4fc0 ∧ y.2.q = []
def allowance (k : Nat) (l r : Tr) (a : HalfP) :=
  remaining (k-1) l a.l + remaining (k-1) r a.r + 13 + max (Z.fz l) (Z.fz r)
def FillRunF (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf m n : Nat) (l r : Tr) (i k z : Nat) (es : List PEnt)
    (fuel : Nat) (s : MachineState) (a : HalfP) :=
  Amt im s (fillP m (nextP (context u pos tops ds tree lf) l (k-1) (2*z))
    (nextP (context u pos tops ds tree lf) r (k-1) (2*z+1)) fuel a)
    (allowance k l r a) (FillResult u m n l r i k es s a)
def Fill (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf m n : Nat) (l r : Tr) (i k z : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {a : HalfP} {fuel : Nat},
    l.cap+r.cap ≤ fuel+a.s → (i = 1 → es = []) → Walk.Env s u pos tops ds →
    s.pc = 0x4d80 → Here s i → Live u m n l r i es s a →
    FillRunF im u pos tops ds tree lf m n l r i k z es fuel s a
theorem next_tip (hw : Walk.At im) (blocks : Blocks im) (site : Site u i k z (.tip n)) :
    Next im u pos tops ds tree lf i k z (.tip n) := by
  intro s A env pc here x6 at' ev idx lt
  cases A with
  | join => exact at'.elim
  | tip es =>
    change es.length < n at lt
    obtain ⟨⟨d,rfl,_⟩,il,hk,ii,hz⟩ := site
    have eq : k = 0 := by omega
    clear hk
    subst k
    rw [d] at hz ii lt
    have act := env.eighth hw blocks pc hz (by rw [← ii]; exact here) x6 lt tree lf
    rw [← ii] at act
    rw [nextP,if_pos (show es.length < fLimit u i.log2 by rw [d]; exact lt)]
    refine Amt.bind act ?_ ?_
    · have h := Nat.mul_le_mul_right (price 0) (show es.length+1 ≤ fLimit u (u+3) from lt)
      rw [Nat.succ_mul] at h
      simp only [remaining,Tr.lazyAt,paid,d,Z.fz]
      change _ + 768 ≤ _ at h; omega
    · rintro t e fee b bill ⟨hb,res⟩
      refine Amt.pure ⟨?_,True.intro,?_,?_⟩
      · simp only [Even,List.length_append,List.length_cons,List.length_nil,d]; omega
      · simp only [paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]; omega
      · simp only [if_true]
        refine ⟨?_,.tip es,e,rfl,rfl,ev,idx,s,Travel.refl,at',here,?_⟩
        · simp only [paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
          have : price 0 = 768 := by decide
          omega
        · rw [Staged,if_pos (by omega)]; exact res
theorem next_join (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (site : Site u i k z (.join m n l r)) (il : 2 ≤ i)
    (fill : Fill im u pos tops ds tree lf m n l r i k z) :
    Next im u pos tops ds tree lf i k z (.join m n l r) := by
  intro s A env pc here _ at' ev idx lt
  cases A with
  | tip => exact at'.elim
  | join es L R st q =>
    change es.length < n at lt
    have posk : 0 < k := by have := site.ht; have := depth site.shape.2.2.1; omega
    rw [if_neg (by omega)] at pc
    have run := fill (a := ⟨L,R,st,q⟩) (fuel := l.cap+r.cap) (es := es)
      (by omega) (by omega) env pc here ⟨at',ev,idx⟩
    have space := remaining_join (m := m) (st := st) (q := q) (k := k)
      lt ev.2.2.2.1 ev.2.2.2.2
    have bridge : 32+feeAt k+77 ≤ price k := by
      have := cost k (site.small env.hi)
      unfold feeAt price; omega
    rw [nextP,if_pos lt]
    unfold FillRunF at run
    refine Amt.bind run (by simp only [allowance,Z.fz]; omega) ?_
    rintro t ⟨ok,⟨a,b,j,qs⟩⟩ fee calls le ⟨trip,⟨data,even,refs⟩,spent,exit⟩
    dsimp only at data even refs spent exit
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false] at exit
      refine Amt.pure ⟨even,refs,?_,?_⟩
      · simp only [amount,paid] at spent ⊢; omega
      · simp only [Bool.false_eq_true,if_false]
        refine ⟨?_,exit.2.1,rfl,trip,data⟩
        have := exit.1; simp only [amount,paid,Z.fz] at this ⊢; omega
    | true =>
      simp only [if_true] at exit
      obtain ⟨bill,pt,ne,there⟩ := exit
      cases qs with
      | nil => exact absurd rfl ne
      | cons p tail =>
        have act := join_entry (tree := tree) (lf := lf) hc hw blocks (trip.frame.env env)
          il site.shape site.ix site.bound pt there data even refs lt
        rw [← site.ht] at act
        refine Amt.bind act ?_ ?_
        · simp only [allowance,Z.fz] at le ⊢; omega
        · rintro w e c blocks hc' ⟨hb,left,right,v,move,atV,node,stage⟩
          refine Amt.pure ⟨⟨by simp; omega,even.2⟩,refs.pop e left right,?_,?_⟩
          · simp only [amount,paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
              at spent ⊢
            omega
          · simp only [if_true]
            refine ⟨?_,.join es a b j tail,e,rfl,rfl,⟨even.1,even.2⟩,
              ⟨fun g hg => refs.1 g (List.mem_cons_of_mem _ hg),refs.2⟩,
              v,trip.trans move,atV,node,stage⟩
            simp only [amount,paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
              at bill ⊢
            omega
theorem Live.same (f : Live u m n l r i es s h)
    (hu : 4 ≤ u) (hv : u ≤ 6) (site : Site u i k z (.join m n l r))
    (mem : ∀ a, t.getMem a = s.getMem a) : Live u m n l r i es t h :=
  ⟨f.tree.move hu hv site.lo site.shape f.even f.refs (Kept.of_eq mem)
    (fun _ _ _ => Same.of_eq mem),f.even,f.refs⟩
theorem fill_stop (hc : At im) (site : Site u i k z (.join m n l r)) (env : Walk.Env s u pos tops ds)
    (pc : s.pc = 0x4d80) (here : Here s i) (f : Live u m n l r i es s h)
    (enough : l.cap+r.cap ≤ fuel+h.s)
    (stop : h.q ≠ [] ∨ fuel = 0 ∨
      (plan u).capacity (2*i+h.s%2) ≤ countAt s (stateAddr (2*i+h.s%2))) :
    FillRunF im u pos tops ds tree lf m n l r i k z es fuel s h := by
  unfold FillRunF
  by_cases wait : h.q ≠ []
  · have ans : ∀ nl nr, fillP m nl nr fuel h = pure (true,h) := by
      intro nl nr
      have empty := List.isEmpty_eq_false_iff.mpr wait
      cases fuel <;> simp [fillP,empty]
    rw [ans]
    exact Amt.pure ⟨Travel.refl,f,by simp,by simp [pc,wait,here]⟩
  have empty := not_not.mp wait
  obtain ⟨_,ll,lr,el,er⟩ := f.even
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  have left := (al.recorded site.kids.1.shape el rfl).1
  have right := (ar.recorded site.kids.2.shape er rfl).1
  have full : (plan u).capacity (2*i+h.s%2) ≤ countAt s (stateAddr (2*i+h.s%2)) := by
    rcases stop with w|e|g
    · contradiction
    · have := Z.Even.capZ el
      have := Z.Even.capZ er
      rcases Nat.mod_two_eq_zero_or_one h.s with eq|eq
      · rw [eq,Nat.add_zero,site.kids.1.cap,left]; omega
      · rw [eq,site.kids.2.cap,right]; omega
    · exact g
  rw [empty] at cur
  obtain ⟨t,c,fee,step,_,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_neg (Nat.not_lt.mpr full)] at exit
  have ans : ∀ ctx, fillP m (nextP ctx l (k-1) (2*z)) (nextP ctx r (k-1) (2*z+1))
      fuel h = pure (false,h) := by
    intro ctx
    cases fuel with
    | zero => simp [fillP,empty]
    | succ fuel =>
      by_cases side : h.s%2 = 0
      · rw [side,Nat.add_zero,site.kids.1.cap,left] at full
        simp [fillP,empty,side,Z.next_full el full]
        rw [← empty]
      · rw [show h.s%2 = 1 by omega,site.kids.2.cap,right] at full
        simp [fillP,empty,side,Z.next_full er full]
        rw [← empty]
  rw [ans]
  refine (Amt.steps (Q := FillResult u m n l r i k es s h) (k1 := 13) (K := 0)
    step fee fee (Amt.pure ?_)).mono (by unfold allowance; omega) (fun _ _ _ _ _ g => g)
  refine ⟨Travel.same reg (by decide) mem,f.same env.lo env.hi site mem,by simp,?_⟩
  simp only [Bool.false_eq_true,if_false]
  exact ⟨by omega,exit,empty⟩
theorem resume {c calls : Nat} {b : HalfP}
    (bill : fee+77+amount price k h ≤ amount price k b)
    (num : calls+amount ftsWeight k h = amount ftsWeight k b)
    (trip : Travel u s v i) (limit : c ≤ 64) (step : Steps im t (c-12) c v)
    (live : Live u m n l r i es v b)
    (run : FillRunF im u pos tops ds tree lf m n l r i k z es fuel v b) :
    Amt im t (fillP m (nextP (context u pos tops ds tree lf) l (k-1) (2*z))
      (nextP (context u pos tops ds tree lf) r (k-1) (2*z+1)) fuel b)
      (remaining (k-1) l h.l + remaining (k-1) r h.r + max (Z.fz l) (Z.fz r) - fee)
      (fun w y d q => FillResult u m n l r i k es s h w y (13+(fee+d)) (calls+q)) := by
  have ml := paid_le (k := k-1) (w := price) live.even.2.2.2.1
  have mr := paid_le (k := k-1) (w := price) live.even.2.2.2.2
  unfold FillRunF at run
  refine (Amt.steps (k1 := 64) (K := allowance k l r b) step (by omega) limit
    (run.mono le_rfl ?_)).mono ?_ (fun _ _ _ _ _ g => g)
  · rintro w y d q _ ⟨move,st,ct,budget⟩
    refine ⟨trip.trans move,st,by omega,?_⟩
    split at budget <;> rename_i eq
    · rw [if_pos eq]; exact ⟨by have := budget.1; omega,budget.2⟩
    · rw [if_neg eq]; exact ⟨by have := budget.1; omega,budget.2⟩
  · unfold allowance remaining; unfold amount at bill; omega
theorem fill_left (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x4d80) (here : Here s i)
    (f : Live u m n l r i es s h) (root : i = 1 → es = []) (empty : h.q = [])
    (side : h.s%2 = 0)
    (lt : countAt s (stateAddr (2*i+h.s%2)) < (plan u).capacity (2*i+h.s%2))
    (next : Next im u pos tops ds tree lf (2*i) (k-1) (2*z) l)
    (again : ∀ {w : MachineState} {b : HalfP}, b.s = h.s+1 → w.pc = 0x4d80 → Here w i →
      Frame s w → Live u m n l r i es w b → FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b) :
    FillRunF im u pos tops ds tree lf m n l r i k z es (fuel+1) s h := by
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  obtain ⟨_,_,_,el,er⟩ := f.even
  obtain ⟨_,_,xl,xr⟩ := f.refs
  rw [empty] at cur
  obtain ⟨v,c,fee,step,node,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_pos lt] at exit
  have ct := (al.recorded site.kids.1.shape el rfl).1
  simp only [side,Nat.add_zero,ct,site.kids.1.cap,← site.kids.1.ht] at node exit lt
  have start : Travel u s v (2*i) := Travel.same reg (by decide) mem
  have fv := f.same env.lo env.hi site mem
  have run := next (start.frame.env env) exit.1 node exit.2 fv.tree.2.2.2.2.1 el xl lt
  have il := site.lo
  have ih := site.limit
  unfold FillRunF
  rw [fillP,if_neg (by simp [empty]),if_pos side,
    show allowance k l r h = 13 + (remaining (k-1) l h.l + remaining (k-1) r h.r +
      max (Z.fz l) (Z.fz r)) by unfold allowance; omega]
  refine Amt.steps step fee fee (Amt.bind run (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨eb,ib,num,res⟩
  dsimp only at eb ib num res
  have change (w : MachineState) (b : PSt) (trip : Travel u v w (2*i))
      (len : b.es = h.l.es) (at' : StateAt u w l (2*i) b) (ev : Even l b) (idx : Indexed b) :
      Travel u s w i ∧ Live u m n l r i es w ⟨b,h.r,h.s,[]⟩ := by
    have out := start.trans trip
    have up := out.up (a := 0) (by decide)
    have g := out.far i il ih (fun sub => by have := sub.geZ; omega)
    have sub : Under u s w (2*i+1) := fun j b hi =>
      out.far j (by have := b.geZ; omega) hi (fun a => Sub.neZ il a b)
    have sibling := ar.move env.lo env.hi (by omega) site.kids.2.shape er xr
      (g.kids _ (by omega) (by omega)) sub
    exact ⟨up,f.change env.lo env.hi il site.shape root empty up g
      at' sibling ev er idx xr len rfl⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at res ⊢
    obtain ⟨bill,pt,len,trip,at'⟩ := res
    obtain ⟨up,move⟩ := change t b trip len at' eb ib
    refine Amt.pure ⟨up,?_,by simp only [amount]; omega,?_⟩
    · simpa only [empty] using move
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by simp only [amount]; omega,pt,empty⟩
  | true =>
    simp only [if_true] at res ⊢
    obtain ⟨bill,B,e,rfl,len,ev,idx,w,trip,at',there,stage⟩ := res
    obtain ⟨up,move⟩ := change w B trip len at' ev idx
    obtain ⟨out,c,limit,put,pout,node',write,done⟩ :=
      move.left hw env.lo env.hi (up.frame.env env).desc ((up.frame.env env).args 0 (by decide)).sp il site.shape root side there stage eb ib
    have all := up.trans write
    exact resume (h := h) (by simp only [amount]; omega)
      (by simp only [amount]; omega) all limit put done
      (again rfl pout node' all.frame done)
theorem fill_right (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x4d80) (here : Here s i)
    (f : Live u m n l r i es s h) (root : i = 1 → es = []) (empty : h.q = [])
    (side : h.s%2 = 1)
    (lt : countAt s (stateAddr (2*i+h.s%2)) < (plan u).capacity (2*i+h.s%2))
    (next : Next im u pos tops ds tree lf (2*i+1) (k-1) (2*z+1) r)
    (again : ∀ {w : MachineState} {b : HalfP}, b.s = h.s+1 → w.pc = 0x4d80 → Here w i →
      Frame s w → Live u m n l r i es w b → FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b) :
    FillRunF im u pos tops ds tree lf m n l r i k z es (fuel+1) s h := by
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  obtain ⟨_,_,_,el,er⟩ := f.even
  obtain ⟨_,_,xl,xr⟩ := f.refs
  rw [empty] at cur
  obtain ⟨v,c,fee,step,node,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_pos lt] at exit
  have ct := (ar.recorded site.kids.2.shape er rfl).1
  simp only [side,ct,site.kids.2.cap,← site.kids.2.ht] at node exit lt
  have start : Travel u s v (2*i+1) := Travel.same reg (by decide) mem
  have fv := f.same env.lo env.hi site mem
  have run := next (start.frame.env env) exit.1 node exit.2 fv.tree.2.2.2.2.2 er xr lt
  have il := site.lo
  have ih := site.limit
  unfold FillRunF
  rw [fillP,if_neg (by simp [empty]),if_neg (by omega : ¬ h.s%2 = 0),
    show allowance k l r h = 13 + (remaining (k-1) l h.l + remaining (k-1) r h.r +
      max (Z.fz l) (Z.fz r)) by unfold allowance; omega]
  refine Amt.steps step fee fee (Amt.bind run (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨eb,ib,num,res⟩
  dsimp only at eb ib num res
  have change (w : MachineState) (b : PSt) (trip : Travel u v w (2*i+1))
      (len : b.es = h.r.es) (at' : StateAt u w r (2*i+1) b) (ev : Even r b) (idx : Indexed b) :
      Travel u s w i ∧ Live u m n l r i es w ⟨h.l,b,h.s,[]⟩ := by
    have out := start.trans trip
    have up := out.up (a := 1) (by decide)
    have g := out.far i il ih (fun sub => by have := sub.geZ; omega)
    have sub : Under u s w (2*i) := fun j b hi =>
      out.far j (by have := b.geZ; omega) hi (fun a => Sub.neZ il b a)
    have sibling := al.move env.lo env.hi (by omega) site.kids.1.shape el xl
      (g.kids _ (by omega) (by omega)) sub
    exact ⟨up,f.change env.lo env.hi il site.shape root empty up g
      sibling at' el ev xl idx rfl len⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at res ⊢
    obtain ⟨bill,pt,len,trip,at'⟩ := res
    obtain ⟨up,move⟩ := change t b trip len at' eb ib
    refine Amt.pure ⟨up,?_,by simp only [amount]; omega,?_⟩
    · simpa only [empty] using move
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by simp only [amount]; omega,pt,empty⟩
  | true =>
    simp only [if_true] at res ⊢
    obtain ⟨bill,B,e,rfl,len,ev,idx,w,trip,at',there,stage⟩ := res
    obtain ⟨up,move⟩ := change w B trip len at' ev idx
    obtain ⟨out,c,limit,put,pout,node',write,done⟩ :=
      move.right hw env.lo env.hi (up.frame.env env).desc ((up.frame.env env).args 0 (by decide)).sp il site.shape root side there stage eb ib
    have all := up.trans write
    exact resume (h := h) (by simp only [amount]; omega)
      (by simp only [amount]; omega) all limit put done
      (again rfl pout node' all.frame done)
theorem fill_ok (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (left : Next im u pos tops ds tree lf (2*i) (k-1) (2*z) l)
    (right : Next im u pos tops ds tree lf (2*i+1) (k-1) (2*z+1) r) :
    Fill im u pos tops ds tree lf m n l r i k z := by
  intro s es a fuel enough root env pc here f
  induction fuel generalizing s a with
  | zero => exact fill_stop hc site env pc here f enough (Or.inr (Or.inl rfl))
  | succ fuel ih =>
    by_cases wait : a.q ≠ []
    · exact fill_stop hc site env pc here f enough (Or.inl wait)
    have empty := not_not.mp wait
    by_cases room : countAt s (stateAddr (2*i+a.s%2)) < (plan u).capacity (2*i+a.s%2)
    · have again {w : MachineState} {b : HalfP} (step : b.s = a.s+1) (pw : w.pc = 0x4d80)
          (node : Here w i) (fx : Frame s w) (live : Live u m n l r i es w b) :
          FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b :=
        ih (by omega) (fx.env env) pw node live
      rcases Nat.mod_two_eq_zero_or_one a.s with side|side
      · exact fill_left hc hw site env pc here f root empty side room left again
      · exact fill_right hc hw site env pc here f root empty side room right again
    · exact fill_stop hc site env pc here f enough (Or.inr (Or.inr (Nat.le_of_not_gt room)))
theorem next_ok (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (site : Site u i k z tr) (il : 2 ≤ i) : Next im u pos tops ds tree lf i k z tr := by
  induction tr generalizing i k z with
  | tip => exact next_tip hw blocks site
  | join m n l r left right =>
    have := site.lo
    intro s A env
    exact next_join hc hw blocks site il (fill_ok hc hw site
      (left site.kids.1 (by omega)) (right site.kids.2 (by omega))) env
theorem root_fill (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (shape : Describes u 0 (.join m n l r)) :
    Fill im u pos tops ds tree lf m n l r 1 (u+3) 0 := by
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  intro s es a fuel enough root env
  exact fill_ok hc hw site (next_ok hc hw blocks site.kids.1 (by decide))
    (next_ok hc hw blocks site.kids.2 (by decide)) enough root env
theorem Site.failure (site : Site u i k z tr) : Z.fz tr ≤ 27*k+6 := by
  induction tr generalizing i k z with
  | tip => simp [Z.fz]
  | join m n l r hl hr =>
    have := hl site.kids.1
    have := hr site.kids.2
    have := site.ht
    have := depth site.shape.2.2.1
    rw [Z.fz]; omega
theorem root_slab (hu : 4 ≤ u) (hv : u ≤ 6) (lo : 2 ≤ i) (hi : i ≤ 3)
    (shape : Describes u i.log2 tr) (data : StateAt u s tr i A) (ev : Even tr A) :
    RootSlab s ((plan u).entry i) A := by
  obtain ⟨_,le,save⟩ := data.recorded shape ev rfl
  have lg : i.log2 < 2 := (Nat.log2_lt (by omega)).mpr (by omega)
  rw [ListAt,if_neg (by omega)] at save
  obtain ⟨al,lb,ub,cap⟩ := slab hu hv lo ((Nat.log2_lt (by omega)).mp (by omega))
  exact RootSlab.of_saved save al lb (by unfold MS_TAB_END; omega) (by omega)
structure Waiting (u m n : Nat) (l r : Tr) (t : MachineState) (h : HalfP) : Prop where
  pc : t.pc = 0x4fc4
  live : Live u m n l r 1 [] t {h with q := h.q.tail}
  before : ∃ s p q, Cursor (plan u) s 1 h.s h.q ∧ MemEqOutside (takeRange 1) s t ∧
    h.q = p::q ∧ t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1)
  valid : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length
  short : h.q.length ≤ max l.cap r.cap
  here : Here t 1
  left : RootSlab t ((plan u).entry 2) h.l
  right : RootSlab t ((plan u).entry 3) h.r
theorem Live.short (live : Live u m n l r i es s h) :
    h.q.length ≤ max l.cap r.cap := by
  obtain ⟨_,xs,_,ch,eq⟩ := live.tree.2.2.1
  unfold partners at eq
  have sub : xs ⊆ List.range (max l.cap r.cap) := by
    intro x hx
    have e := live.refs.1
    rw [eq] at e
    have z := e _ (List.mem_map_of_mem hx)
    have := Z.Even.capZ live.even.2.2.2.1
    have := Z.Even.capZ live.even.2.2.2.2
    rw [List.mem_range]
    split at z <;> simp only at z <;> omega
  rw [eq,List.length_map]
  simpa using (List.subperm_of_subset (Retry.Job.chain_nodup ch) sub).length_le
theorem dequeue (hc : At im) (env : Walk.Env s u pos tops ds)
    (shape : Describes u 0 (.join m n l r)) (pc : s.pc = 0x4d80) (here : Here s 1)
    (live : Live u m n l r 1 [] s h) (ne : h.q ≠ []) :
    ∃ t c, c ≤ 32 ∧ Steps im s c c t ∧ Travel u s t 1 ∧ Waiting u m n l r t h := by
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  obtain ⟨L,R,st,qs⟩ := h
  cases qs with
  | nil => exact absurd rfl ne
  | cons p q =>
    obtain ⟨t,c,fee,step,pt,_,pop⟩ := dispatch (z := 0) hc env pc shape (by decide)
      rfl here live.tree live.even live.refs
    obtain ⟨far,next⟩ := pop.tree env.lo env.hi le_rfl shape live.tree live.even live.refs (fun _ => rfl)
    have mem : MemEqOutside (takeRange 1) s t := fun a ha =>
      pop.mem a (fun x hx => ha x (List.mem_append_left _ hx))
    refine ⟨t,c,fee,step,pop.travel (by decide) far,pt,
      ⟨next,live.even,⟨fun g hg => live.refs.1 g (List.mem_cons_of_mem _ hg),live.refs.2⟩⟩,
      ⟨s,p,q,live.tree.2.2.1,mem,rfl,pop.left,pop.right⟩,live.refs.1,live.short,pop.here,?_,?_⟩
    · exact root_slab env.lo env.hi (by decide) (by decide) site.kids.1.shape
        next.2.2.2.2.1 live.even.2.2.2.1
    · exact root_slab env.lo env.hi (by decide) (by decide) site.kids.2.shape
        next.2.2.2.2.2 live.even.2.2.2.2
def fillCost (u : Nat) (l r : Tr) (h : HalfP) :=
  remaining (u+2) l h.l + remaining (u+2) r h.r + 272
def RootResult (u m n : Nat) (l r : Tr) (s : MachineState) (h : HalfP)
    (t : MachineState) (y : Bool × HalfP) (fee blocks : Nat) :=
  Travel u s t 1 ∧ blocks + amount ftsWeight (u+3) h = amount ftsWeight (u+3) y.2 ∧
  if y.1 then fee+amount price (u+3) h ≤ amount price (u+3) y.2+32 ∧
    h.s < y.2.s ∧ Waiting u m n l r t y.2
  else t.pc = 0x4fc0 ∧ y.2.q = [] ∧ Live u m n l r 1 [] t y.2
theorem root_run (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (shape : Describes u 0 (.join m n l r)) (env : Walk.Env s u pos tops ds)
    (pc : s.pc = 0x4d80) (here : Here s 1) (live : Live u m n l r 1 [] s h) (empty : h.q = []) :
    let ctx := context u pos tops ds tree lf
    Amt im s (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (fillCost u l r h) (RootResult u m n l r s h) := by
  intro ctx
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  have small := site.failure
  rw [Z.fz] at small
  have := env.hi
  have budget : allowance (u+3) l r h + 32 ≤ fillCost u l r h := by
    simp only [allowance,fillCost,show u+3-1 = u+2 by omega]
    omega
  have run := root_fill (tree := tree) (lf := lf) hc hw blocks shape
    (fuel := l.cap+r.cap) (by omega) (fun _ => rfl) env pc here live
  unfold FillRunF at run
  have read := Wk.Amt.inv run (fill_advance _ h)
  rw [← bind_pure (fillP ..)]
  refine Amt.bind read (by omega) ?_
  rintro t y fee calls le ⟨⟨travel,data,spent,exit⟩,_,progress⟩
  split at exit <;> rename_i eq
  · obtain ⟨bill,pt,ne,node⟩ := exit
    obtain ⟨w,c,charge,step,move,wait⟩ := dequeue hc (travel.frame.env env) shape pt node data ne
    refine (Amt.steps (k1 := 32) (K := 0) step charge charge
      (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ g => g)
    refine ⟨travel.trans move,by omega,?_⟩
    rw [if_pos eq]
    exact ⟨by omega,progress empty ne,wait⟩
  · refine Amt.pure ⟨travel,by omega,?_⟩
    rw [if_neg eq]
    exact ⟨exit.2.1,exit.2.2,data⟩
theorem RootResult.blocks {y : Bool × HalfP} {b : Nat}
    (post : RootResult u m n l r s h t y fee b) :
    b + amount ftsWeight (u+3) h ≤ (Tr.join m n l r).lazyHard ftsWeight (u+3) := by
  rw [post.2.1,Tr.lazyHard]
  have ev : Even l y.2.l ∧ Even r y.2.r := by
    have result := post.2.2
    split at result
    · exact result.2.2.live.even.2.2.2
    · exact result.2.2.even.2.2.2
  exact Nat.add_le_add (paid_le ev.1) (paid_le ev.2)
def initial (l r : Tr) : HalfP := ⟨PSt.init l,PSt.init r,0,[]⟩
theorem initial_cost (u m n : Nat) (l r : Tr) :
    fillCost u l r (initial l r) + 130*(Tr.join m n l r).lazyHard ftsWeight (u+3) =
      192*(Tr.join m n l r).lazyHard (fun _ => 1) (u+3) +
      194*(Tr.join m n l r).lazyHard ftsWeight (u+3) + 272 := by
  simp only [fillCost,initial,remaining,Tr.lazyHard,paid_init,Nat.sub_zero,price_eq,
    show u+3-1 = u+2 by omega,← Retry.Job.most_eq]
  omega
theorem room_first (hu : 4 ≤ u) (hv : u ≤ 6) (eq : ftsShape u = .join m n l r) :
    fillCost u l r (initial l r) + 130*(ftsShape u).lazyHard ftsWeight (u+3) +
      SFit.sortBelow false (ftsShape u) + 1999728 = Wk.listBudget u := by
  have total := Wk.sum_tab (show u < 7 by omega)
  rw [Wk.tabTr,if_neg (by omega),Wk.msSum,if_neg (by omega),if_neg (by omega)] at total
  rw [eq] at total ⊢
  rw [initial_cost]
  omega
theorem first_run (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x4d80) (here : Here s 1)
    (init : Packed.TreeAt (plan u) s (ftsShape u) 1 (PSt.init (ftsShape u)))
    (eq : ftsShape u = .join m n l r) :
    let ctx := context u pos tops ds tree lf
    Amt im s (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) (initial l r))
      (fillCost u l r (initial l r)) (RootResult u m n l r s (initial l r)) := by
  have shape := describes_fts env.lo
  rw [eq] at shape init
  exact root_run hc hw blocks shape env pc here
    ⟨StateAt.initial init,Z.even_init _,indexed_init (.join m n l r)⟩ rfl
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}
variable {im : Image} {pos tree lf fee fuel : Nat} {tops : List (Node × Node)} {ds : List Nat}
  {A B : PSt} {h : HalfP} {tr : Tr}
theorem Waiting.offers {U : Up} {count : Nat} (hc : PartnersAt im) (ret : Word)
    (env : Walk.Env s u pos tops ds) (a : Waiting u m n l r s h)
    (uy : U.y = 0) (up : UpOK U) (fix : OfferFix U s)
    (offers : ub s 112 = W count) (budget : ub s 120 = W j)
    (nz : 1 ≤ count) (hn : count < 2 ^ 32) (hj : j < 2 ^ 32) :
    let v := (s.setReg .x3 ret).setPC rootPC
    let ctx := context u pos tops ds U.tree U.lf
    Amt im v (offP ctx (PairedVerify.choose0 U.cr) (u+3) h.l h.r h.q count j)
      (43 + 58*h.q.length + 13800*(j+1))
      (RootPost U 0xf90000 ((plan u).entry (2+h.s%2)) count j h v) := by
  intro v ctx
  obtain ⟨w,p,q,cur,mem,pq,xl,xr⟩ := a.before
  have large : 4 ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u+4)
  have ask : ∀ a b, ctx.ask (u+3) 0 0 a b = wireHWots U.y U.tree U.lf 0 a b := by
    simp [ctx,upCtx,uy]
  have main := packed_offers hc (s := v) (F := 0xf90000) (h := h) rfl cur mem pq a.valid
    a.here.row xl xr (env.desc.node 2 (by decide) (by omega)).2.1
    (env.desc.node 3 (by decide) (by omega)).2.1
    ⟨a.left.align,a.left.low,a.left.high,a.left.short,a.left.values⟩
    ⟨a.right.align,a.right.low,a.right.high,a.right.short,a.right.values⟩
    up (fix.placed (fun _ _ => rfl)) (env.args 0 (by decide)).sp
    (by decide) (by decide) (by decide) offers budget ask nz hn hj
  rw [uy,layer_zero] at main
  exact main
theorem offer_mem (mem : MemEqOutside (rootRange 0xf90000) s t)
    (a : Nat) (ok : a = 0xf90078 ∨ 0x1060 ≤ a ∧ a < 0x1260 ∨
      0x40000 ≤ a ∧ a < 0xb40000 ∧ (a < stateAddr 1+32 ∨ stateAddr 1+40 ≤ a)) :
    t.getMem (W a) = s.getMem (W a) := by
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [rootRange,UB]
  unfold stateAddr at *
  omega
theorem Waiting.restart (a : Waiting u m n l r s h) (hu : 4 ≤ u) (hv : u ≤ 6)
    (shape : Describes u 0 (.join m n l r)) (mem : MemEqOutside (rootRange 0xf90000) s t)
    (empty : t.getMem (W (stateAddr 1+32)) = 0) :
    Live u m n l r 1 [] t {h with q := []} := by
  have keep := offer_mem mem
  obtain ⟨kids,same⟩ := high_from (first := 2) (s := s) (t := t) (by decide) le_rfl hu hv
    (fun z zl zh => keep z (by unfold stateAddr; omega))
  have lim : 4 ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u+4)
  have size : 1 < 2^(u+3) := Nat.one_lt_pow (by omega) (by decide)
  have sl : Describes u (2*1).log2 l := shape.2.2.1
  have sr : Describes u (2*1+1).log2 r := shape.2.2.2
  obtain ⟨⟨cnt,_,cur,ch,al,ar⟩,ev,ix⟩ := a.live
  have lc := (al.recorded sl ev.2.2.2.1 rfl).2.1
  have rc := (ar.recorded sr ev.2.2.2.2 rfl).2.1
  have row := keep (stateAddr 1+24) (by decide)
  refine ⟨⟨?_,?_,⟨by rw [row]; exact cur.1,[],by rw [empty]; rfl,True.intro,rfl⟩,?_,?_,?_⟩,
    ev,⟨by simp,ix.2⟩⟩
  · unfold countAt
    rw [row]
    exact cnt
  · simp [ListAt,show Nat.log2 1 = 0 from rfl,Saved,Entries,EntsAt]
  · obtain ⟨_,lo,hi⟩ := bucket hu hv le_rfl size
    exact queues_move (fun j jl jh => kids j jl (by omega))
      (fun z zl zh => keep z (by unfold stateAddr; omega)) hu hv le_rfl size shape.1 lc rc ch
  · exact al.move hu hv (by decide) sl ev.2.2.2.1 ix.2.2.1 (kids _ le_rfl (by omega))
      (fun j sub => same j sub.geZ)
  · exact ar.move hu hv (by decide) sr ev.2.2.2.2 ix.2.2.2 (kids _ (by decide) (by omega))
      (fun j sub => same j (by have := sub.geZ; omega))
theorem restart_env (env : Walk.Env s u pos tops ds)
    (regs : RegsPreserved Retry.changed s t) (radix : t.getReg .x23 = 135)
    (mem : MemEqOutside (rootRange 0xf90000) s t) : Walk.Env t u pos tops ds := by
  refine env_keep env (Walk.rows_keep env.lo env.hi env.desc ?_)
    (regs _ (by decide)) (regs _ (by decide)) radix ?_
  · intro k hk n hn
    apply offer_mem mem
    unfold stateAddr
    omega
  · intro a _ ha
    apply offer_mem mem
    unfold stateAddr
    omega
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
