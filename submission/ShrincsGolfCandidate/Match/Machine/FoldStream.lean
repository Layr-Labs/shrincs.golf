-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier disk starts at 0xfff910, so the decoded fold stream is read at 0xfff630.
-- Modified 2026-12-20 (Yukon, M3: heavy kernel checks split into ranges; proof-only; ours)
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Copyright 2026 PiHiker. Distributed under the Apache License, Version 2.0.
import ShrincsGolfCandidate.Match.Machine.FoldBook
import ShrincsGolfCandidate.Match.Machine.DpCalls

namespace ShrincsGolfCandidate.S2769.Machine.FoldStream

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (read_away split_data data_words)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def key (i : Nat) := (extractByte (W (cells.getD (i / 8) 0)) (i % 8)).toNat
def lookup (i : Nat) := cells.getD (55 + key i) 0
def src := wordsLE cells
def dst := (dataSections.take 2).flatMap Prod.snd

theorem src_len : src.length = 1264 := by rw [src,wordsLE_length,cells_len]
private theorem m3_drop_step {α : Type} {a b : List α} (n w : Nat)
    (h1 : (a.drop n).take w = (b.drop n).take w) (h2 : a.drop (n + w) = b.drop (n + w)) :
    a.drop n = b.drop n := by
  rw [← List.take_append_drop w (a.drop n), ← List.take_append_drop w (b.drop n), h1, List.drop_drop,
    List.drop_drop, h2]
private theorem dstEqT0 : (dst.drop 0).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 0).take 219 := by decide +kernel
private theorem dstEqT1 : (dst.drop 219).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 219).take 219 := by decide +kernel
private theorem dstEqT2 : (dst.drop 438).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 438).take 219 := by decide +kernel
private theorem dstEqT3 : (dst.drop 657).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 657).take 219 := by decide +kernel
private theorem dstEqT4 : (dst.drop 876).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 876).take 219 := by decide +kernel
private theorem dstEqT5 : (dst.drop 1095).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 1095).take 219 := by decide +kernel
private theorem dstEqT6 : (dst.drop 1314).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 1314).take 219 := by decide +kernel
private theorem dstEqT7 : (dst.drop 1533).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 1533).take 219 := by decide +kernel
private theorem dstEqT8 : (dst.drop 1752).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 1752).take 219 := by decide +kernel
private theorem dstEqT9 : (dst.drop 1971).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 1971).take 219 := by decide +kernel
private theorem dstEqT10 : (dst.drop 2190).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 2190).take 219 := by decide +kernel
private theorem dstEqT11 : (dst.drop 2409).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 2409).take 219 := by decide +kernel
private theorem dstEqT12 : (dst.drop 2628).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 2628).take 219 := by decide +kernel
private theorem dstEqT13 : (dst.drop 2847).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 2847).take 219 := by decide +kernel
private theorem dstEqT14 : (dst.drop 3066).take 219 =
    ((wordsLE ((List.range 438).map lookup)).drop 3066).take 219 := by decide +kernel
private theorem dstEqT15 : dst.drop 3285 =
    (wordsLE ((List.range 438).map lookup)).drop 3285 := by decide +kernel
theorem dst_eq : dst = wordsLE ((List.range 438).map lookup) :=
  m3_drop_step 0 219 dstEqT0
    (m3_drop_step 219 219 dstEqT1
    (m3_drop_step 438 219 dstEqT2
    (m3_drop_step 657 219 dstEqT3
    (m3_drop_step 876 219 dstEqT4
    (m3_drop_step 1095 219 dstEqT5
    (m3_drop_step 1314 219 dstEqT6
    (m3_drop_step 1533 219 dstEqT7
    (m3_drop_step 1752 219 dstEqT8
    (m3_drop_step 1971 219 dstEqT9
    (m3_drop_step 2190 219 dstEqT10
    (m3_drop_step 2409 219 dstEqT11
    (m3_drop_step 2628 219 dstEqT12
    (m3_drop_step 2847 219 dstEqT13
    (m3_drop_step 3066 219 dstEqT14
    (dstEqT15)))))))))))))))
theorem dst_len : dst.length = 3504 := by
  rw [dst_eq,wordsLE_length,List.length_map,List.length_range]

theorem key_lt {i : Nat} (hi : i < 438) : key i < 103 := by
  have h : (List.range 438).all (fun j => decide (key j < 103)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private theorem load_word {s : MachineState} {a : Nat} {r : List Nat}
    (h : DataAt (wordsLE r) a s) (i : Nat) (hi : i < r.length) :
    s.getMem (W (a+8*i)) = W (r.getD i 0) := by
  have hd : r.getD i 0 = r[i] := by simp [List.getD,hi]
  rw [hd]
  have eq : wordsLE r = wordsLE (r.take i) ++
      (bytesLE r[i] 8 ++ wordsLE (r.drop (i+1))) := by
    conv_lhs => rw [← List.take_append_drop i r, List.drop_eq_getElem_cons hi]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  rw [eq] at h
  have l : (wordsLE (r.take i)).length = 8*i := by
    rw [wordsLE_length,List.length_take,min_eq_left hi.le,Nat.mul_comm]
  have r0 := (split_data (b:=a+8*i) h (by rw [l]) (by rw [l];omega)).2
  have b0 := (split_data (b:=a+8*i+8) r0 (by simp [bytesLE]) (by simp [bytesLE])).1
  have t := b0 0 (by simp [bytesLE])
  rw [List.drop_zero,List.take_of_length_le (by simp [bytesLE]),read_word] at t
  exact t

abbrev tape : Nat := 0xfff630
abbrev start : Nat := 0xff3c90

private theorem input {s : MachineState} (h : DataAt src tape s)
    {i : Nat} (hi : i < 438) :
    (s.getByte (W (tape+i))).zeroExtend 64 = W (key i) ∧
      s.getMem (W (tape+440 + 8 * key i)) = W (lookup i) := by
  have ha : (W tape).toNat = tape := by decide
  have hb := getByte_aligned_eq s (W tape) (by decide) (i / 8) (i % 8)
    (Nat.mod_lt _ (by decide)) (by rw [ha]; unfold tape; omega)
  have load := load_word (r:=cells) h (i/8) (by rw [cells_len];omega)
  unfold W at hb load ha ⊢
  rw [ha, Nat.div_add_mod, bv_ofNat_add, load] at hb
  constructor
  · rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [key,W,BitVec.zeroExtend,BitVec.toNat_setWidth]
  · rw [show tape+440+8*key i=tape+8*(55+key i) by omega]
    exact load_word (r:=cells) h _ (by rw [cells_len];have := key_lt hi;omega)


def restCode : List (BitVec 32) := [
  0x00381813#32,0x01050833#32,0x00283803#32,0x0104b023#32,
  0x00140413#32,0x00848493#32,0xfea412e3#32]
def bodyCode : List (BitVec 32) := 0x00044803#32 :: restCode
shrincs_block restBlock := symRun {} restCode 0x1000#64 8

variable {s t : MachineState} {im : Image} {pc : Word}

structure At (s : MachineState) (i : Nat) : Prop where
  ia : s.getReg .x8 = W (tape+i)
  oa : s.getReg .x9 = W (start+8*i)
  lim : s.getReg .x10 = W (tape+438)

private theorem index_step {i : Nat} (hc : CodeAt im pc bodyCode)
    (hp : s.pc = pc) (h : At s i) (hi : i < 438) (ld : DataAt src tape s) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc + 4#64 ∧ At t i ∧
      t.getReg .x16 = W (key i) ∧ t.getReg .x11 = s.getReg .x11 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch im s = some (.base (.LBU .x16 .x8 0#12)) :=
    (CodeAt.fetch_at hc 0 0x00044803#32 rfl s (by simpa using hp)).trans rfl
  have hx : s.getReg .x8 + signExtend12 0#12 = W (tape+i) := by
    rw [h.ia]
    exact BitVec.add_zero _
  have st := Steps.of_lbu hf (by
    rw [hx]
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape MEMORY_BYTES;omega
    · omega)
  rw [hx,(input ld hi).1] at st
  refine ⟨_,st,?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact congrArg (· + 4#64) hp
  · exact h.ia
  · exact h.oa
  · exact h.lim
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (by decide)
  · rfl
  · intro a; rfl

private theorem rest_step {i : Nat} (hc : CodeAt im (pc+4#64) restCode)
    (hp : s.pc = pc + 4#64) (h : At s i) (hi : i < 438)
    (ix : s.getReg .x16 = W (key i))
    (word : s.getMem (W (tape+440 + 8*key i)) = W (lookup i)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = (if i+1 = 438 then pc+32#64 else pc) ∧
      At t (i+1) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getMem (W (start+8*i)) = W (lookup i) ∧
      MemEqOutside [(start+8*i,start+8*(i+1))] s t := by
  have addr : s.getReg .x10 + (s.getReg .x16 <<< ((3#64).toNat % 64)) + 2#64 =
      W (tape+440+8*key i) := by
    rw [h.lim,ix,BitVec.shiftLeft_eq_mul_twoPow]
    change W (tape+438) + (W (key i) * W 8) + W 2 = _
    unfold W
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
    congr 1
    omega
  have hl := key_lt hi
  have val : accessValid (W (tape+440+8*key i)) 8 = true := by
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape MEMORY_BYTES
      omega
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape
      omega
  have out : accessValid (W (start+8*i) + 0#64) 8 = true :=
    safeWord (a:=start+8*i) (off:=0) (by unfold start;omega) (by decide)
      (by unfold start MEMORY_BYTES;omega)
  have run := symRun_reloc restBlock rfl hc s hp (by
    simp only [Result.obligs,restBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.oa,addr,val,out,and_self])
  let q := restBlock.res.pc.eval s + ((pc+4#64)-0x1000#64)
  let t := restBlock.res.st.toState s q
  have step : s.getReg .x8 + 1#64 = W (tape+(i+1)) := by
    rw [h.ia,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have finish : s.getReg .x8 + 1#64 = s.getReg .x10 ↔ i+1=438 := by
    rw [step,h.lim,← BitVec.toNat_inj]
    unfold W tape
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    omega
  refine ⟨t,run,?_,⟨step,?_,h.lim⟩,rfl,?_,?_⟩
  · dsimp only [t,SymState.toState_pc,q]
    simp only [restBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,finish]
    split_ifs
    · exact bv_reloc_off pc 4#64 4124#64 32#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 4#64 4092#64 0#64 rfl
  · change s.getReg .x9 + 8#64 = _
    rw [h.oa,show start+8*(i+1) = start+8*i+8 by omega]
    exact bv_ofNat_add _ 8
  · rw [show t = restBlock.res.st.toState s q from rfl,SymState.toState_getMem]
    simp only [restBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.oa,addr,
      BitVec.add_zero,if_true,word]
  · rw [show start+8*(i+1) = start+8*i+8 by omega]
    apply region s q .x9 h.oa (len:=8) (by unfold start MEMORY_BYTES;omega)
    intro kv hk
    simp only [restBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

private theorem go (hc : CodeAt im pc bodyCode) (n : Nat) {s : MachineState} {i : Nat}
    (hi : i+n=438) (hp : s.pc = if i=438 then pc+32#64 else pc)
    (h : At s i) (ld : DataAt src tape s) :
    ∃ t, Steps im s (8*n) (8*n) t ∧ t.pc = pc+32#64 ∧
      t.getReg .x9 = W 0xff4a40 ∧ t.getReg .x11 = s.getReg .x11 ∧
      (∀ j, i ≤ j → j < 438 → t.getMem (W (start+8*j)) = W (lookup j)) ∧
      MemEqOutside [(start+8*i,0xff4a40)] s t := by
  induction n generalizing i s with
  | zero =>
    have : i=438 := by omega
    subst i
    rw [if_pos rfl] at hp
    exact ⟨s,Steps.refl _,hp,h.oa,rfl,fun j hj lt => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    have lt : i < 438 := by omega
    rw [if_neg (Nat.ne_of_lt lt)] at hp
    obtain ⟨u,su,up,ua,ux,ur,um⟩ := index_step hc hp h lt ld
    have code' : CodeAt im (pc+4#64) restCode := CodeAt.sub hc 1 7 (by decide)
    obtain ⟨v,uv,vp,va,vr,vw,vm⟩ :=
      rest_step code' up ua lt ux ((um _).trans (input ld lt).2)
    have vl : DataAt src tape v := by
      apply DpBoot.keep_data ld
      · intro x l _
        exact (vm x (by simp only [List.forall_mem_singleton]
                        unfold tape at l
                        unfold start
                        omega)).trans (um x)
      · rw [src_len];decide
    obtain ⟨t,vt,tp,td,tr,tw,tm⟩ := ih (i:=i+1) (by omega) vp va vl
    rw [show 8*(n+1)=8+8*n by omega]
    refine ⟨t,(su.trans uv).trans vt,tp,td,tr.trans (vr.trans ur),?_,?_⟩
    · intro j hj lj
      by_cases eq : j=i
      · subst j
        rw [read_away tm (by unfold start MEMORY_BYTES;omega) (by omega)]
        exact vw
      · exact tw j (by omega) lj
    · intro a ha
      simp only [List.forall_mem_singleton] at ha
      exact (tm a (by simp; omega)).trans
        ((vm a (by simp; unfold start at *; omega)).trans (um a))

theorem run (hc : CodeAt im pc bodyCode) (hp : s.pc = pc)
    (ha : s.getReg .x8 = W tape) (hd : s.getReg .x9 = W start)
    (hl : s.getReg .x10 = W (tape+438)) (ld : DataAt src tape s) :
    ∃ t, Steps im s 3504 3504 t ∧ t.pc = pc+32#64 ∧
      t.getReg .x9 = W 0xff4a40 ∧ t.getReg .x11 = s.getReg .x11 ∧
      DataAt dst start t ∧ MemEqOutside [(start,0xff4a40)] s t := by
  obtain ⟨t,st,tp,td,tr,tw,tm⟩ := go hc 438 (s:=s) (i:=0) rfl hp ⟨ha,hd,hl⟩ ld
  refine ⟨t,st,tp,td,tr,?_,?_⟩
  · rw [dst_eq]
    apply data_words
    intro j hj
    rw [List.length_map,List.length_range] at hj
    simp only [List.getElem_map,List.getElem_range]
    exact tw j (Nat.zero_le _) hj
  · exact fun x hx => tm x hx

end ShrincsGolfCandidate.S2769.Machine.FoldStream
