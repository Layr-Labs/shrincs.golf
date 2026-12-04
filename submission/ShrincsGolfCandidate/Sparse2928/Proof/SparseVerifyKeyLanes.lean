import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyKeyBytes
namespace ShrincsGolfCandidate.Sparse2928.VerifyKeyLanes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyKeyBytes
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def pins:=pin (pin SymState.init .x2 0xffea70) .x8 32
shrincs_block b0 := symRunAux {} (Images.verifyCode.drop 1146) 0x21e8 4 pins
shrincs_block b1 := symRunAux {} (Images.verifyCode.drop 1150) 0x21f8 4 pins
shrincs_block b2 := symRunAux {} (Images.verifyCode.drop 1154) 0x2208 4 pins
shrincs_block b3 := symRunAux {} (Images.verifyCode.drop 1158) 0x2218 3 pins
shrincs_block b4 := symRunAux {} (Images.verifyCode.drop 1161) 0x2224 4 pins
shrincs_block b5 := symRunAux {} (Images.verifyCode.drop 1165) 0x2234 4 pins
shrincs_block b6 := symRunAux {} (Images.verifyCode.drop 1169) 0x2244 4 pins
shrincs_block b7 := symRunAux {} (Images.verifyCode.drop 1173) 0x2254 4 pins
shrincs_block b8 := symRunAux {} (Images.verifyCode.drop 1177) 0x2264 4 pins
shrincs_block b9 := symRunAux {} (Images.verifyCode.drop 1181) 0x2274 4 pins
shrincs_block b10 := symRunAux {} (Images.verifyCode.drop 1185) 0x2284 4 pins
shrincs_block b11 := symRunAux {} (Images.verifyCode.drop 1189) 0x2294 3 pins
shrincs_block b12 := symRunAux {} (Images.verifyCode.drop 1192) 0x22a0 4 pins
shrincs_block b13 := symRunAux {} (Images.verifyCode.drop 1196) 0x22b0 4 pins
shrincs_block b14 := symRunAux {} (Images.verifyCode.drop 1200) 0x22c0 4 pins
shrincs_block b15 := symRunAux {} (Images.verifyCode.drop 1204) 0x22d0 5 pins

def start:Fin 16→Word:= ![0x21e8,0x21f8,0x2208,0x2218,0x2224,0x2234,0x2244,0x2254,0x2264,0x2274,0x2284,0x2294,0x22a0,0x22b0,0x22c0,0x22d0]
def len:Fin 16→Nat:= ![4,4,4,3,4,4,4,4,4,4,4,3,4,4,4,5]
def prog:Fin 16→Rv.Result:= ![b0.res,b1.res,b2.res,b3.res,b4.res,b5.res,b6.res,b7.res,b8.res,b9.res,b10.res,b11.res,b12.res,b13.res,b14.res,b15.res]
def lane (i:Fin 16):Fin 8:=⟨i.val%8,by omega⟩
def half (i:Fin 16):Fin 2:=⟨i.val/8,by omega⟩
def badPC (i:Fin 16):Word:=if i.val=7 ∨ i.val=8 then 0x22e8 else 0x22e4
def advance (i:Fin 16):Word:=if h:i.val+1<16 then start ⟨i.val+1,h⟩ else 0x22e8

structure Memory (s:MachineState) (pk n:Fin 2→Word):Prop where
  sp:s.getReg .x2=0xffea70
  ptr:s.getReg .x8=32
  keyLo:s.getMem 32=pk 0
  keyHi:s.getMem 40=pk 1
  lo:s.getMem 0xffeae8=n 0
  hi:s.getMem 0xffeaf0=n 1
  saved:VerifyTail.Return s

structure Scan (s:MachineState) (i:Fin 16) (pk n:Fin 2→Word):Prop extends Memory s pk n where
  pc:s.pc=start i
  low : (0 < i.val) → (i.val < 8) → s.getReg .x10 = n 0
  high : (8 < i.val) → s.getReg .x11 = n 1
  zero : (i.val = 8) → s.getReg .x10 = 0

def equal (pk n:Fin 2→Word) (i:Fin 16):Prop:=byteWord (pk (half i)) (lane i)=byteWord (n (half i)) (lane i)
instance (pk n:Fin 2→Word) (i:Fin 16):Decidable (equal pk n i):=inferInstanceAs (Decidable (_=_))

theorem ordinary (s:MachineState) (i:Fin 16) (pk n:Fin 2→Word) (h:Scan s i pk n):
    Steps Images.verifyImage s (len i) (len i) ((prog i).toState s):=by
  have en:pins.toState s (start i)=s:=pin_entry (pin_entry (init_entry s h.pc) h.sp) h.ptr
  fin_cases i
  · exact block_steps b0 (codeAt_drop Images.verifyImage 0x21e8 1146 rfl (by decide)) trivial en
  · exact block_steps b1 (codeAt_drop Images.verifyImage 0x21f8 1150 rfl (by decide)) trivial en
  · exact block_steps b2 (codeAt_drop Images.verifyImage 0x2208 1154 rfl (by decide)) trivial en
  · exact block_steps b3 (codeAt_drop Images.verifyImage 0x2218 1158 rfl (by decide)) trivial en
  · exact block_steps b4 (codeAt_drop Images.verifyImage 0x2224 1161 rfl (by decide)) trivial en
  · exact block_steps b5 (codeAt_drop Images.verifyImage 0x2234 1165 rfl (by decide)) trivial en
  · exact block_steps b6 (codeAt_drop Images.verifyImage 0x2244 1169 rfl (by decide)) trivial en
  · exact block_steps b7 (codeAt_drop Images.verifyImage 0x2254 1173 rfl (by decide)) trivial en
  · exact block_steps b8 (codeAt_drop Images.verifyImage 0x2264 1177 rfl (by decide)) trivial en
  · exact block_steps b9 (codeAt_drop Images.verifyImage 0x2274 1181 rfl (by decide)) trivial en
  · exact block_steps b10 (codeAt_drop Images.verifyImage 0x2284 1185 rfl (by decide)) trivial en
  · exact block_steps b11 (codeAt_drop Images.verifyImage 0x2294 1189 rfl (by decide)) trivial en
  · exact block_steps b12 (codeAt_drop Images.verifyImage 0x22a0 1192 rfl (by decide)) trivial en
  · exact block_steps b13 (codeAt_drop Images.verifyImage 0x22b0 1196 rfl (by decide)) trivial en
  · exact block_steps b14 (codeAt_drop Images.verifyImage 0x22c0 1200 rfl (by decide)) trivial en
  · exact block_steps b15 (codeAt_drop Images.verifyImage 0x22d0 1204 rfl (by decide)) trivial en

theorem stepPC (s:MachineState) (i:Fin 15) (pk n:Fin 2→Word) (h:Scan s i.castSucc pk n):
    ((prog i.castSucc).toState s).pc=if equal pk n i.castSucc then advance i.castSucc else badPC i.castSucc := by
  fin_cases i
  · change (if !(byteWord (s.getMem 32) 0==taken (s.getMem 0xffeae8) 0) then 0x22e4 else 0x21f8)=_
    rw [bits, h.keyLo, h.lo]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 0=byteWord (n 0) 0 then _ else _
    by_cases eq:byteWord (pk 0) 0=byteWord (n 0) 0 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 1==taken (s.getReg .x10) 1) then 0x22e4 else 0x2208)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 1=byteWord (n 0) 1 then _ else _
    by_cases eq:byteWord (pk 0) 1=byteWord (n 0) 1 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 2==taken (s.getReg .x10) 2) then 0x22e4 else 0x2218)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 2=byteWord (n 0) 2 then _ else _
    by_cases eq:byteWord (pk 0) 2=byteWord (n 0) 2 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 3==taken (s.getReg .x10) 3) then 0x22e4 else 0x2224)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 3=byteWord (n 0) 3 then _ else _
    by_cases eq:byteWord (pk 0) 3=byteWord (n 0) 3 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 4==taken (s.getReg .x10) 4) then 0x22e4 else 0x2234)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 4=byteWord (n 0) 4 then _ else _
    by_cases eq:byteWord (pk 0) 4=byteWord (n 0) 4 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 5==taken (s.getReg .x10) 5) then 0x22e4 else 0x2244)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 5=byteWord (n 0) 5 then _ else _
    by_cases eq:byteWord (pk 0) 5=byteWord (n 0) 5 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 6==taken (s.getReg .x10) 6) then 0x22e4 else 0x2254)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 6=byteWord (n 0) 6 then _ else _
    by_cases eq:byteWord (pk 0) 6=byteWord (n 0) 6 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 32) 7==taken (s.getReg .x10) 7) then 0x22e8 else 0x2264)=_
    rw [bits, h.keyLo, h.low (by decide) (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 0) 7=byteWord (n 0) 7 then _ else _
    by_cases eq:byteWord (pk 0) 7=byteWord (n 0) 7 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 0==taken (s.getMem 0xffeaf0) 0) then 0x22e8 else 0x2274)=_
    rw [bits, h.keyHi, h.hi]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 0=byteWord (n 1) 0 then _ else _
    by_cases eq:byteWord (pk 1) 0=byteWord (n 1) 0 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 1==taken (s.getReg .x11) 1) then 0x22e4 else 0x2284)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 1=byteWord (n 1) 1 then _ else _
    by_cases eq:byteWord (pk 1) 1=byteWord (n 1) 1 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 2==taken (s.getReg .x11) 2) then 0x22e4 else 0x2294)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 2=byteWord (n 1) 2 then _ else _
    by_cases eq:byteWord (pk 1) 2=byteWord (n 1) 2 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 3==taken (s.getReg .x11) 3) then 0x22e4 else 0x22a0)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 3=byteWord (n 1) 3 then _ else _
    by_cases eq:byteWord (pk 1) 3=byteWord (n 1) 3 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 4==taken (s.getReg .x11) 4) then 0x22e4 else 0x22b0)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 4=byteWord (n 1) 4 then _ else _
    by_cases eq:byteWord (pk 1) 4=byteWord (n 1) 4 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 5==taken (s.getReg .x11) 5) then 0x22e4 else 0x22c0)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 5=byteWord (n 1) 5 then _ else _
    by_cases eq:byteWord (pk 1) 5=byteWord (n 1) 5 <;> simp [eq,advance,badPC,start]
  · change (if !(byteWord (s.getMem 40) 6==taken (s.getReg .x11) 6) then 0x22e4 else 0x22d0)=_
    rw [bits, h.keyHi, h.high (by decide)]
    change (if !(_==_) then _ else _) = if byteWord (pk 1) 6=byteWord (n 1) 6 then _ else _
    by_cases eq:byteWord (pk 1) 6=byteWord (n 1) 6 <;> simp [eq,advance,badPC,start]

theorem memory (s:MachineState) (i:Fin 16) (pk n:Fin 2→Word) (h:Scan s i pk n):
    Memory ((prog i).toState s) pk n:=by
  fin_cases i <;> exact ⟨rfl,rfl,h.keyLo,h.keyHi,h.lo,h.hi,⟨rfl,h.saved.innermost,h.saved.outermost⟩⟩

theorem success (s:MachineState) (i:Fin 15) (pk n:Fin 2→Word) (h:Scan s i.castSucc pk n) (ok:equal pk n i.castSucc):
    Scan ((prog i.castSucc).toState s) i.succ pk n := by
  refine ⟨memory s _ pk n h,?_,?_,?_,?_⟩
  · rw [stepPC s i pk n h,if_pos ok];unfold advance;rw [dif_pos (show i.castSucc.val+1<16 by change i.val+1<16;omega)];rfl
  · fin_cases i <;> intro a b <;> first | exact h.lo | exact h.low (by decide) (by decide) | exact False.elim (absurd b (by decide))
  · fin_cases i <;> intro a <;> first | exact h.hi | exact h.high (by decide) | exact False.elim (absurd a (by decide))
  · fin_cases i <;> intro a <;> first | rfl | exact False.elim (absurd a (by decide))

shrincs_block fail := pathRun {} Images.verifyImage 0x22e8 1 0x22e4 SymState.init
theorem failStep (s:MachineState) (pc:s.pc=0x22e4):Steps Images.verifyImage s 1 1 (fail.res.toState s):=
  path_steps fail trivial (init_entry s pc)

end ShrincsGolfCandidate.Sparse2928.VerifyKeyLanes
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyKeyLanes.success
