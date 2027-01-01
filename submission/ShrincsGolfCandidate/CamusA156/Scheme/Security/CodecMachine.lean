-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxRecDepth 8192
section
namespace A156.CodecMachine
open R1R2.Wire Vector156 A156.Codec
structure NodeABI where
 lo : UInt64
 hi : UInt64
 top : UInt64
 deriving DecidableEq,Repr
def NodeABI.val (n : NodeABI) : Nat :=
 n.lo.toNat + 2 ^ 64 * (n.hi.toNat + 2 ^ 64 * n.top.toNat)
structure WireABI where
 salt0 : UInt64
 salt1 : UInt64
 chain : Fin 132→ NodeABI
 stream : Fin 66→ UInt64
 matched : Fin 36→ UInt8
 nonce : Fin 5→ UInt8
 quotLo : Fin 5→ UInt64
 quotHi : Fin 5→ UInt64
@[ext]
theorem WireABI.ext {a b : WireABI}
    (hs0 : a.salt0=b.salt0)
    (hs1 : a.salt1=b.salt1)
    (hc : a.chain=b.chain)
    (hst : a.stream=b.stream)
    (hm : a.matched=b.matched)
    (hn : a.nonce=b.nonce)
    (hql : a.quotLo=b.quotLo)
    (hqh : a.quotHi=b.quotHi) : a=b:=by
  cases a; cases b; cases hs0; cases hs1; cases hc; cases hst; cases hm; cases hn; cases hql; cases hqh; rfl
def toWireABI (v : CodecValue) : WireABI where
 salt0:=UInt64.ofNat (v.salt.val % 2 ^ 64)
 salt1:=UInt64.ofNat (v.salt.val / 2 ^ 64)
 chain i :=
   let lo121:=(v.chain i).lo.val
   let h:=(v.chain i).hi.val
   { lo  := UInt64.ofNat (lo121 % 2 ^ 64)
     hi:=UInt64.ofNat ((lo121 / 2 ^ 64) + (h % 128) * 2 ^ 57)
     top:=UInt64.ofNat (h / 128) }
 stream k :=
   if k.val < 65 then UInt64.ofNat (v.stream.toNat / 2 ^ (64 * k.val) % 2 ^ 64) else 0
 matched i:=UInt8.ofNat (v.matched i).val
 nonce k := match k.val with
   | 0=>UInt8.ofNat v.nonces.n0.val
   | 1=>UInt8.ofNat v.nonces.n1.val
   | 2=>UInt8.ofNat v.nonces.n2.val
   | 3=>UInt8.ofNat v.nonces.n3.val
   | _=>UInt8.ofNat v.nonces.n4.val
 quotLo k := match k.val with
   | 0=>UInt64.ofNat ((v.quot .top).lo.val % 2 ^ 64)
   | 1=>UInt64.ofNat ((v.quot .layer0).lo.val % 2 ^ 64)
   | 2=>UInt64.ofNat ((v.quot .layer1).lo.val % 2 ^ 64)
   | 3=>UInt64.ofNat ((v.quot .layer2).lo.val % 2 ^ 64)
   | _=>UInt64.ofNat ((v.quot .layer3).lo.val % 2 ^ 64)
 quotHi k := match k.val with
   | 0=>UInt64.ofNat ((v.quot .top).lo.val / 2 ^ 64 + (v.quot .top).hi.val * 2 ^ 20)
   | 1=>UInt64.ofNat ((v.quot .layer0).lo.val / 2 ^ 64 + (v.quot .layer0).hi.val * 2 ^ 40)
   | 2=>UInt64.ofNat ((v.quot .layer1).lo.val / 2 ^ 64 + (v.quot .layer1).hi.val * 2 ^ 40)
   | 3=>UInt64.ofNat ((v.quot .layer2).lo.val / 2 ^ 64 + (v.quot .layer2).hi.val * 2 ^ 40)
   | _=>UInt64.ofNat ((v.quot .layer3).lo.val / 2 ^ 64 + (v.quot .layer3).hi.val * 2 ^ 40)
def srcWord (xs : List UInt8) (wi : Nat) : Nat :=
 let b0:=(xs.getD (4 * wi + 0) 0).toNat
 let b1:=(xs.getD (4 * wi + 1) 0).toNat
 let b2:=(xs.getD (4 * wi + 2) 0).toNat
 let b3:=(xs.getD (4 * wi + 3) 0).toNat
 b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
def getU64 (src : Nat→ Nat) (bitPos : Nat) : UInt64 :=
 let wi:=bitPos / 32
 let sh:=bitPos % 32
 let w0 : UInt64:=UInt64.ofNat (src wi)
 let w1 : UInt64:=UInt64.ofNat (src (wi + 1))
 let acc : UInt64:=(w0 >>> UInt64.ofNat sh) ||| (w1 <<< UInt64.ofNat (32 - sh))
 if sh ≠ 0 then
  acc ||| (UInt64.ofNat (src (wi + 2)) <<< UInt64.ofNat (64 - sh))
 else
  acc
def initLimbs (src : Nat→ Nat) : List Nat :=
 (List.range 40).map (fun i=>src (646 + i) / 2 ^ 25 + 128 * (src (647 + i) % 2 ^ 25))
 ++ [src 686 / 2 ^ 25]
def limbsVal : List Nat→ Nat
 | []=>0
 | d :: ds=>d + base * limbsVal ds
def divLimbsDesc : List Nat→ Nat × List Nat
 | []=>(0,[])
 | d :: ds =>
  let (remHigh,qsHigh):=divLimbsDesc ds
  let s:=step remHigh d
  (s % groupRadix,(s / groupRadix) :: qsHigh)
def unpackFour (r : Nat) : List Nat :=
 let a:=r / 24336
 let lo:=r % 24336
 [lo % 156,lo / 156,a % 156,a / 156]
def runPassesAux (v : List Nat) (digs : List Nat) : (j : Nat)→ List Nat × List Nat
 | 0=>(v,digs)
 | j + 1 =>
  let (vPrev,digsPrev):=runPassesAux v digs j
  let wid:=limbs j
  let (rem,qs):=divLimbsDesc (vPrev.take wid)
  let vNext:=qs ++ vPrev.drop wid
  (vNext,digsPrev ++ unpackFour rem)
def runPasses (v0 : List Nat) : List Nat × List Nat :=
 runPassesAux v0 [] 42
def mask64 (k : UInt64) : UInt64:=((1 : UInt64) <<< k) - 1
def decodeFromPasses (src : Nat→ Nat) (vFinal hiDigs : List Nat) : Option WireABI :=
 let v0:=vFinal.getD 0 0
 let v1:=vFinal.getD 1 0
 let v2:=vFinal.getD 2 0
 let tr:=v0 + base * v1
 if v2 ≠ 0∨tr ≥ side then
   none
 else
   let n0:=tr % 8; let t1:=tr / 8
   let n1:=t1 % 8; let t2:=t1 / 8
   let n2:=t2 % 9; let t3:=t2 / 9
   let n3:=t3 % 12; let t4:=t3 / 12
   let n4:=t4 % 28; let t5:=t4 / 28
   let qhi0:=t5 % 200; let t6:=t5 / 200
   let qhi1:=t6 % 192; let t7:=t6 / 192
   let qhi2:=t7 % 165; let t8:=t7 / 165
   let qhi3:=t8 % 192; let qhi4:=t8 / 192
   let salt0:=getU64 src 0
   let salt1:=getU64 src 64 &&& mask64 33
   let chain : Fin 132 → NodeABI := fun i =>
     let bp:=97 + 121 * i.val
     let lo64:=getU64 src bp
     let mid57:=getU64 src (bp + 64) &&& mask64 57
     let h : UInt64:=UInt64.ofNat (hiDigs.getD i.val 0)
     { lo  := lo64
       hi:=mid57 ||| ((h &&& 0x7F) <<< 57)
       top:=h >>> 7 }
   let stream : Fin 66 → UInt64 := fun w =>
     if w.val < 64 then
       getU64 src (16069 + 64 * w.val)
     else if w.val=64 then
       getU64 src 20165 &&& mask64 32
     else
       0
   let matched : Fin 36 → UInt8 := fun i =>
     UInt8.ofNat (hiDigs.getD (132 + i.val) 0)
   let nonce : Fin 5 → UInt8 := fun k => match k.val with
     | 0=>UInt8.ofNat n0
     | 1=>UInt8.ofNat n1
     | 2=>UInt8.ofNat n2
     | 3=>UInt8.ofNat n3
     | _=>UInt8.ofNat n4
   let quotLo : Fin 5 → UInt64 := fun k => match k.val with
     | 0=>getU64 src 20197
     | 1=>getU64 src 20281
     | 2=>getU64 src 20385
     | 3=>getU64 src 20489
     | _=>getU64 src 20593
   let quotHi : Fin 5 → UInt64 := fun k => match k.val with
     | 0=>(getU64 src 20261 &&& mask64 20) ||| (UInt64.ofNat qhi0 <<< 20)
     | 1=>(getU64 src 20345 &&& mask64 40) ||| (UInt64.ofNat qhi1 <<< 40)
     | 2=>(getU64 src 20449 &&& mask64 40) ||| (UInt64.ofNat qhi2 <<< 40)
     | 3=>(getU64 src 20553 &&& mask64 40) ||| (UInt64.ofNat qhi3 <<< 40)
     | _=>(getU64 src 20657 &&& mask64 40) ||| (UInt64.ofNat qhi4 <<< 40)
   some { salt0,salt1,chain,stream,matched,nonce,quotLo,quotHi }
def decodeC (xs : List UInt8) : Option WireABI :=
 if xs.length ≠ 2747 then
  none
 else
  let src:=srcWord xs
  let rp:=runPasses (initLimbs src)
  decodeFromPasses src rp.1 rp.2
end A156.CodecMachine
end
section
namespace A156.CodecMachine
open R1R2.Wire Vector156 A156.Codec
theorem uint64_ext {a b : UInt64} (h : a.toNat=b.toNat) : a=b:=by
  cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq h
theorem uint8_ext {a b : UInt8} (h : a.toNat=b.toNat) : a=b:=by
  cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq h
theorem uint64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat=n:=by
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]
theorem nat_or_mul_two_pow {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k)=a + b * 2 ^ k:=by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.add_comm,Nat.mul_comm b (2 ^ k),Nat.testBit_two_pow_mul_add _ ha]
  by_cases hi : i < k
  · rw [if_pos hi,Nat.testBit_two_pow_mul,decide_eq_false (by omega),Bool.false_and,Bool.or_false]
  · rw [if_neg hi,
      Nat.testBit_lt_two_pow (by have : 2 ^ k ≤ 2 ^ i:=Nat.pow_le_pow_right (by decide) (by omega); omega),
      Bool.false_or,Nat.testBit_two_pow_mul,decide_eq_true (by omega),Bool.true_and]
theorem mask64_toNat {k : Nat} (hk : k < 64) :
    (mask64 (UInt64.ofNat k)).toNat=2 ^ k - 1:=by
  have hk_pow : 2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by decide) hk
  have h1 : ((1 : UInt64) <<< UInt64.ofNat k).toNat=2 ^ k:=by
    rw [UInt64.toNat_shiftLeft, uint64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt hk,Nat.shiftLeft_eq]
    have h1n : (1 : UInt64).toNat=1:=rfl
    rw [h1n,Nat.one_mul,Nat.mod_eq_of_lt hk_pow]
  have hpos : 1 ≤ 2 ^ k:=Nat.one_le_pow k 2 (by decide)
  unfold mask64
  rw [UInt64.toNat_sub_of_le (a:=(1 : UInt64) <<< UInt64.ofNat k) (b:=1) (by
    show (1 : UInt64).toNat ≤ ((1 : UInt64) <<< UInt64.ofNat k).toNat
    rw [h1]; exact hpos)]
  rw [h1]
  rfl
theorem uint64_and_mask64 (x : UInt64) {k : Nat} (hk : k < 64) :
    (x &&& mask64 (UInt64.ofNat k)).toNat=x.toNat % 2 ^ k:=by
  rw [UInt64.toNat_and,mask64_toNat hk,Nat.and_two_pow_sub_one_eq_mod]
theorem uint64_or_shiftLeft {a b : UInt64} {k : Nat} (hk : k < 64)
    (ha : a.toNat < 2 ^ k) (hb : b.toNat < 2 ^ (64 - k)) :
    (a ||| (b <<< UInt64.ofNat k)).toNat=a.toNat + b.toNat * 2 ^ k:=by
  have hsh : (b <<< UInt64.ofNat k).toNat=b.toNat * 2 ^ k:=by
    rw [UInt64.toNat_shiftLeft, uint64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt]
    have hp : 2 ^ (64 - k) * 2 ^ k=2 ^ 64:=by rw [← Nat.pow_add]; congr 1; omega
    calc b.toNat * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
      _=2 ^ 64:=hp
  rw [UInt64.toNat_or,hsh,nat_or_mul_two_pow ha]
theorem uint64_shiftRight_toNat (x : UInt64) {k : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat=x.toNat / 2 ^ k:=by
  rw [UInt64.toNat_shiftRight, uint64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt hk,Nat.shiftRight_eq_div_pow]
theorem little_mod_base (ys : List UInt8) :
  little ys % base =
   (ys.getD 0 0).toNat + 256 * ((ys.getD 1 0).toNat + 256 *
    ((ys.getD 2 0).toNat + 256 * (ys.getD 3 0).toNat)):=by
 unfold base
 match ys with
 | []=>simp [little]
 | [b0] =>
  have h0:=b0.toNat_lt
  simp only [little,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
   Option.getD_some,Option.getD_none]
  change (b0.toNat + 256 * 0) % 2 ^ 32=b0.toNat + 256 * (0 + 256 * (0 + 256 * 0))
  omega
 | [b0,b1] =>
  have h0:=b0.toNat_lt; have h1:=b1.toNat_lt
  simp only [little,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
   Option.getD_some,Option.getD_none]
  change (b0.toNat + 256 * (b1.toNat + 256 * 0)) % 2 ^ 32=b0.toNat + 256 * (b1.toNat + 256 * (0 + 256 * 0))
  omega
 | [b0,b1,b2] =>
  have h0:=b0.toNat_lt; have h1:=b1.toNat_lt; have h2:=b2.toNat_lt
  simp only [little,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
   Option.getD_some,Option.getD_none]
  change (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * 0))) % 2 ^ 32 =
   b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * 0))
  omega
 | b0 :: b1 :: b2 :: b3 :: rest =>
  have h0:=b0.toNat_lt; have h1:=b1.toNat_lt; have h2:=b2.toNat_lt; have h3:=b3.toNat_lt
  simp only [little,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  omega
theorem getD_drop (xs : List UInt8) (k i : Nat) :
  (xs.drop k).getD i 0=xs.getD (k + i) 0:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
theorem srcWord_eq_limb (xs : List UInt8) (wi : Nat) :
  srcWord xs wi=limb (little xs) wi:=by
 unfold srcWord limb
 have hb : base ^ wi=256 ^ (4 * wi):=by
  rw [show base=256 ^ 4 by decide,← Nat.pow_mul]
 rw [hb,little_drop,little_mod_base]
 simp only [getD_drop]
theorem srcWord_lt_base (xs : List UInt8) (wi : Nat) : srcWord xs wi < base:=by
 rw [srcWord_eq_limb]
 exact Nat.mod_lt _ (by decide)
theorem getU64_toNat (xs : List UInt8) (bitPos : Nat) :
   (getU64 (srcWord xs) bitPos).toNat=(little xs / 2 ^ bitPos) % 2 ^ 64:=by
 unfold getU64
 dsimp only
 let wi:=bitPos / 32
 let sh:=bitPos % 32
 have hsh : sh < 32:=Nat.mod_lt _ (by decide)
 have hbp : bitPos=32 * wi + sh:=by omega
 let t:=little xs / 2 ^ (32 * wi)
 have hw0 : srcWord xs wi=t % 2 ^ 32:=by
   rw [srcWord_eq_limb,limb,show base=2 ^ 32 by decide,← Nat.pow_mul]
 have hw1 : srcWord xs (wi + 1)=(t / 2 ^ 32) % 2 ^ 32:=by
   rw [srcWord_eq_limb, limb, show base = 2 ^ 32 by decide, ← Nat.pow_mul,
     show 32 * (wi + 1)=32 * wi + 32 by omega,Nat.pow_add,← Nat.div_div_eq_div_mul]
 have hw2 : srcWord xs (wi + 2)=(t / 2 ^ 64) % 2 ^ 32:=by
   rw [srcWord_eq_limb, limb, show base = 2 ^ 32 by decide, ← Nat.pow_mul,
     show 32 * (wi + 2)=32 * wi + 64 by omega,Nat.pow_add,← Nat.div_div_eq_div_mul]
 have htarget : (little xs / 2 ^ bitPos) % 2 ^ 64=(t / 2 ^ sh) % 2 ^ 64:=by
   rw [hbp,Nat.pow_add,← Nat.div_div_eq_div_mul]
 rw [htarget]
 have hw0_lt : srcWord xs wi < 2 ^ 32:=srcWord_lt_base xs wi
 have hw1_lt : srcWord xs (wi + 1) < 2 ^ 32:=srcWord_lt_base xs (wi + 1)
 have hw2_lt : srcWord xs (wi + 2) < 2 ^ 32:=srcWord_lt_base xs (wi + 2)
 have hwo0 : (UInt64.ofNat (srcWord xs wi)).toNat=t % 2 ^ 32:=by
   rw [uint64_ofNat_toNat (by omega),hw0]
 have hwo1 : (UInt64.ofNat (srcWord xs (wi + 1))).toNat=(t / 2 ^ 32) % 2 ^ 32:=by
   rw [uint64_ofNat_toNat (by omega),hw1]
 have hwo2 : (UInt64.ofNat (srcWord xs (wi + 2))).toNat=(t / 2 ^ 64) % 2 ^ 32:=by
   rw [uint64_ofNat_toNat (by omega),hw2]
 change (if sh ≠ 0 then
   ((UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh) |||
     (UInt64.ofNat (srcWord xs (wi + 1)) <<< UInt64.ofNat (32 - sh))) |||
   (UInt64.ofNat (srcWord xs (wi + 2)) <<< UInt64.ofNat (64 - sh))
   else
   (UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh) |||
     (UInt64.ofNat (srcWord xs (wi + 1)) <<< UInt64.ofNat (32 - sh))).toNat=(t / 2 ^ sh) % 2 ^ 64
 by_cases hz : sh=0
 · rw [if_neg (by omega)]
   have hshift0 : (UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh).toNat=t % 2 ^ 32:=by
     rw [uint64_shiftRight_toNat _ (by omega),hwo0,hz,Nat.pow_zero,Nat.div_one]
   have h32 : 32 - sh=32:=by omega
   rw [h32]
   rw [uint64_or_shiftLeft (by decide : 32 < 64)
     (by rw [hshift0]; exact Nat.mod_lt _ (by decide))
     (by rw [hwo1]; exact Nat.mod_lt _ (by decide))]
   rw [hshift0,hwo1,hz,Nat.pow_zero,Nat.div_one]
   have hmod : t % 2 ^ 64=t % 2 ^ 32 + 2 ^ 32 * ((t / 2 ^ 32) % 2 ^ 32):=by
     rw [show (2 : Nat) ^ 64=2 ^ 32 * 2 ^ 32 by decide,Nat.mod_mul]
   omega
 · rw [if_pos hz]
   have hlo : (UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh).toNat=(t % 2 ^ 32) / 2 ^ sh:=by
     rw [uint64_shiftRight_toNat _ (by omega),hwo0]
   have hlo_lt : (UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh).toNat < 2 ^ (32 - sh):=by
     rw [hlo,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
     rw [← Nat.pow_add,show 32 - sh + sh=32 by omega]
     exact Nat.mod_lt _ (by decide)
   have hmid_lt : (UInt64.ofNat (srcWord xs (wi + 1))).toNat < 2 ^ (64 - (32 - sh)):=by
     rw [hwo1]
     exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
       (Nat.pow_le_pow_right (by decide) (by omega))
   have hacc :
       ((UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh) |||
         (UInt64.ofNat (srcWord xs (wi + 1)) <<< UInt64.ofNat (32 - sh))).toNat =
       (t % 2 ^ 32) / 2 ^ sh + ((t / 2 ^ 32) % 2 ^ 32) * 2 ^ (32 - sh):=by
     rw [uint64_or_shiftLeft (by omega) hlo_lt hmid_lt,hlo,hwo1]
   have hacc_lt :
       ((UInt64.ofNat (srcWord xs wi) >>> UInt64.ofNat sh) |||
         (UInt64.ofNat (srcWord xs (wi + 1)) <<< UInt64.ofNat (32 - sh))).toNat < 2 ^ (64 - sh):=by
     rw [hacc]
     have h1 : (t % 2 ^ 32) / 2 ^ sh < 2 ^ (32 - sh):=by rw [← hlo]; exact hlo_lt
     have h2 : (t / 2 ^ 32) % 2 ^ 32 < 2 ^ 32:=Nat.mod_lt _ (by decide)
     have hpow : 2 ^ 32 * 2 ^ (32 - sh)=2 ^ (64 - sh):=by
       rw [← Nat.pow_add]; congr 1; omega
     have hmul : ((t / 2 ^ 32) % 2 ^ 32 + 1) * 2 ^ (32 - sh) ≤ 2 ^ 32 * 2 ^ (32 - sh) :=
       Nat.mul_le_mul_right _ (by omega)
     rw [Nat.add_mul,Nat.one_mul,hpow] at hmul
     omega
   have hhi_shift :
       (UInt64.ofNat (srcWord xs (wi + 2)) <<< UInt64.ofNat (64 - sh)).toNat =
       ((t / 2 ^ 64) % 2 ^ sh) * 2 ^ (64 - sh):=by
     rw [UInt64.toNat_shiftLeft, hwo2, uint64_ofNat_toNat (n := 64 - sh) (by omega),
       Nat.mod_eq_of_lt (by omega : 64 - sh < 64),Nat.shiftLeft_eq]
     have hpow : 2 ^ 64=2 ^ sh * 2 ^ (64 - sh):=by rw [← Nat.pow_add]; congr 1; omega
     conv=>lhs; rhs; rw [hpow]
     rw [Nat.mul_mod_mul_right,
       Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : sh ≤ 32))]
   rw [UInt64.toNat_or,hhi_shift,nat_or_mul_two_pow hacc_lt,hacc]
   have hp1 : 2 ^ 32=2 ^ sh * 2 ^ (32 - sh):=by rw [← Nat.pow_add]; congr 1; omega
   have hp2 : 2 ^ 64=2 ^ 32 * 2 ^ 32:=by decide
   have hp3 : 2 ^ 64=2 ^ (32 - sh) * (2 ^ 32 * 2 ^ sh):=by
     rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega
   have hp4 : 2 ^ (64 - sh)=2 ^ (32 - sh) * 2 ^ 32:=by
     rw [← Nat.pow_add]; congr 1; omega
   have hdiv1 : (t / 2 ^ sh) % 2 ^ (32 - sh)=(t % 2 ^ 32) / 2 ^ sh:=by
     rw [hp1, Nat.mod_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
       Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),Nat.zero_add]
   have hdiv2 : (t / 2 ^ sh) / 2 ^ (32 - sh)=t / 2 ^ 32:=by
     rw [Nat.div_div_eq_div_mul,← hp1]
   have hdiv3 : (t / 2 ^ 32) / 2 ^ 32=t / 2 ^ 64:=by
     rw [Nat.div_div_eq_div_mul,← hp2]
   have hsplit1 : (t / 2 ^ sh) % 2 ^ 64 =
       (t / 2 ^ sh) % 2 ^ (32 - sh) + 2 ^ (32 - sh) * ((t / 2 ^ sh / 2 ^ (32 - sh)) % (2 ^ 32 * 2 ^ sh)):=by
     rw [hp3,Nat.mod_mul]
   have hsplit2 : (t / 2 ^ 32) % (2 ^ 32 * 2 ^ sh) =
       (t / 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((t / 2 ^ 32 / 2 ^ 32) % 2 ^ sh):=by
     rw [Nat.mod_mul]
   rw [hsplit1,hdiv1,hdiv2,hsplit2,hdiv3,Nat.mul_add,← Nat.mul_assoc,← hp4,
     Nat.mul_comm (2 ^ (32 - sh)),Nat.mul_comm (2 ^ (64 - sh)),Nat.add_assoc]
theorem limbsVal_append (xs ys : List Nat) :
  limbsVal (xs ++ ys)=limbsVal xs + base ^ xs.length * limbsVal ys:=by
 induction xs with
 | nil=>simp [limbsVal]
 | cons x xs ih =>
  simp only [List.cons_append,limbsVal,ih,List.length_cons,Nat.pow_succ']
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega
theorem limbsVal_take_of_lt (v : List Nat) (k : Nat) (hlt : limbsVal v < base ^ k) :
   limbsVal (v.take k)=limbsVal v ∧ ∀ d ∈ v.drop k,d=0:=by
 induction k generalizing v with
 | zero =>
   simp only [Nat.pow_zero] at hlt
   have hzero : limbsVal v=0:=by omega
   refine ⟨by simp [limbsVal,hzero],?_⟩
   clear hlt
   induction v with
   | nil=>simp
   | cons x xs ih =>
     simp only [limbsVal] at hzero
     have hx : x=0:=by omega
     have hxs : limbsVal xs=0:=by
       have hb : 0 < base:=by decide
       have : base * limbsVal xs=0:=by omega
       exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
     intro d hd
     simp only [List.drop_zero,List.mem_cons] at hd
     rcases hd with rfl | hmem
     · exact hx
     · exact ih hxs d (by simpa using hmem)
 | succ k ih =>
   cases v with
   | nil=>exact ⟨rfl,fun _ h=>by cases h⟩
   | cons x xs =>
     simp only [limbsVal] at hlt
     have hxs_lt : limbsVal xs < base ^ k:=by
       rw [Nat.pow_succ'] at hlt
       have hb : 0 < base:=by decide
       have : base * limbsVal xs < base * base ^ k:=by omega
       exact Nat.lt_of_mul_lt_mul_left this
     obtain ⟨htake,hdrop⟩:=ih xs hxs_lt
     simp only [List.take_succ_cons,List.drop_succ_cons,limbsVal,htake]
     exact ⟨trivial,hdrop⟩
theorem limbsVal_zero_of_all_zero (v : List Nat) (h : ∀ d ∈ v,d=0) : limbsVal v=0:=by
 induction v with
 | nil=>rfl
 | cons x xs ih =>
  simp only [limbsVal,h x (by simp),ih (fun d hd=>h d (by simp [hd]))]
  decide
theorem limbsVal_of_limbs (n k : Nat) :
  limbsVal ((List.range k).map (limb n))=n % base ^ k:=by
 induction k with
 | zero=>simp [limbsVal,Nat.mod_one]
 | succ k ih =>
  rw [List.range_succ,List.map_append,List.map_singleton,limbsVal_append,
   List.length_map,List.length_range,ih]
  simp only [limbsVal,Nat.mul_zero,Nat.add_zero]
  unfold limb
  rw [Nat.pow_succ,Nat.mod_mul]
theorem initLimbs_spec (xs : List UInt8) (hlen : xs.length=2747) :
   (initLimbs (srcWord xs)).length=41 ∧
   (∀ d ∈ initLimbs (srcWord xs),d < base) ∧
   limbsVal (initLimbs (srcWord xs))=stage (load xs) 0:=by
 have hload : (load xs).toNat=little xs:=load_value xs hlen
 have hlt : little xs < 2 ^ width:=by
   rw [← hload]; exact (load xs).isLt
 have hstage0 : stage (load xs) 0=little xs / 2 ^ 20697:=by
   change (load xs).toNat / 2 ^ 20697=_; rw [hload]
 have hmap : initLimbs (srcWord xs)=(List.range 41).map (limb (little xs / 2 ^ 20697)):=by
   unfold initLimbs
   have h41 : List.range 41=List.range 40 ++ [40]:=List.range_succ
   rw [h41,List.map_append,List.map_singleton]
   congr 1
   · apply List.map_congr_left
     intro i _
     rw [srcWord_eq_limb,srcWord_eq_limb,shifted]
   · simp only [List.cons.injEq,and_true]
     rw [srcWord_eq_limb,shifted,guard_word hlt]
     simp
 refine ⟨by rw [hmap,List.length_map,List.length_range],?_,?_⟩
 · rw [hmap]
   intro d hd
   rw [List.mem_map] at hd
   rcases hd with ⟨i,_,rfl⟩
   exact Nat.mod_lt _ (by decide)
 · rw [hmap,hstage0,limbsVal_of_limbs]
   have hhi : little xs / 2 ^ 20697 < 2 ^ 1283:=by
     rw [← hstage0]; exact high_bound (load xs)
   exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hhi (by decide +kernel))
def divStepsLt62 : List Nat→ Prop
 | []=>True
 | d :: ds =>
  divStepsLt62 ds∧step (divLimbsDesc ds).1 d < 2 ^ 62
theorem divLimbsDesc_spec (ds : List Nat) (hds : ∀ d ∈ ds,d < base) :
   (divLimbsDesc ds).2.length=ds.length ∧
   (∀ q ∈ (divLimbsDesc ds).2,q < base) ∧
   (divLimbsDesc ds).1 < groupRadix ∧
   limbsVal (divLimbsDesc ds).2=limbsVal ds / groupRadix ∧
   (divLimbsDesc ds).1=limbsVal ds % groupRadix ∧
   divStepsLt62 ds:=by
 induction ds with
 | nil =>
   refine ⟨rfl,(fun _ h=>by simp [divLimbsDesc] at h),by decide,rfl,rfl,trivial⟩
 | cons d ds ih =>
   have hd : d < base:=hds d (by simp)
   obtain ⟨hlen,hqb,hrem_lt,hqval,hremval,hlt62⟩ :=
     ih (fun x hx=>hds x (by simp [hx]))
   have hsw:=step_width hrem_lt hd
   have hdiv:=divide_step (limbsVal ds) d
   simp only [divLimbsDesc,limbsVal]
   refine ⟨by simp [hlen],?_,hsw.2.2,?_,?_,⟨hlt62,hsw.1⟩⟩
   · intro q hq
     simp only [List.mem_cons] at hq
     rcases hq with rfl | hmem
     · exact hsw.2.1
     · exact hqb q hmem
   · rw [hqval,hremval]
     have hcomm : d + base * limbsVal ds=limbsVal ds * base + d:=by
       rw [Nat.add_comm,Nat.mul_comm]
     rw [hcomm,hdiv.1,Nat.add_comm,Nat.mul_comm base]
   · rw [hremval]
     have hcomm : d + base * limbsVal ds=limbsVal ds * base + d:=by
       rw [Nat.add_comm,Nat.mul_comm]
     rw [hcomm,hdiv.2]
theorem unpackFour_spec {r : Nat} (hr : r < groupRadix) :
    (unpackFour r).length=4 ∧
    ∀ m < 4,(unpackFour r).getD m 0=(r / 156 ^ m) % 156:=by
  unfold unpackFour
  have hg : groupRadix=156 ^ 4:=factors.2.2.1
  rw [hg] at hr
  refine ⟨rfl,?_⟩
  intro m hm
  match m with
  | 0 =>
    change r % 24336 % 156=r / 156 ^ 0 % 156
    omega
  | 1 =>
    change r % 24336 / 156=r / 156 ^ 1 % 156
    omega
  | 2 =>
    change r / 24336 % 156=r / 156 ^ 2 % 156
    omega
  | 3 =>
    change r / 24336 / 156=r / 156 ^ 3 % 156
    omega
  | _ + 4=>omega
def allPassStepsLt62 (v0 : List Nat) : Nat→ Prop
 | 0=>True
 | j + 1 =>
  allPassStepsLt62 v0 j ∧
  divStepsLt62 ((runPassesAux v0 [] j).1.take (limbs j))
theorem limbs_le_41 (j : Nat) (hj : j < 42) : limbs j ≤ 41:=by
 unfold limbs; omega
theorem runPassesAux_spec (xs : List UInt8) (hlen : xs.length=2747) (j : Nat) (hj : j ≤ 42) :
   (runPassesAux (initLimbs (srcWord xs)) [] j).1.length=41 ∧
   (∀ d ∈ (runPassesAux (initLimbs (srcWord xs)) [] j).1,d < base) ∧
   limbsVal (runPassesAux (initLimbs (srcWord xs)) [] j).1=stage (load xs) j ∧
   (runPassesAux (initLimbs (srcWord xs)) [] j).2.length=4 * j ∧
   (∀ k < 4 * j,(runPassesAux (initLimbs (srcWord xs)) [] j).2.getD k 0 =
     (stage (load xs) 0 / 156 ^ k) % 156) ∧
   allPassStepsLt62 (initLimbs (srcWord xs)) j:=by
 induction j with
 | zero =>
   obtain ⟨hl,hb,hv⟩:=initLimbs_spec xs hlen
   exact ⟨hl,hb,hv,rfl,fun k hk=>by omega,trivial⟩
 | succ j ih =>
   obtain ⟨hv_len,hv_b,hv_val,hd_len,hd_eq,hsteps⟩:=ih (by omega)
   let vPrev:=(runPassesAux (initLimbs (srcWord xs)) [] j).1
   let digsPrev:=(runPassesAux (initLimbs (srcWord xs)) [] j).2
   let wid:=limbs j
   have hj42 : j < 42:=by omega
   have hwid_le : wid ≤ 41:=limbs_le_41 j hj42
   have hstage_lt : limbsVal vPrev < base ^ wid:=by
     rw [hv_val]
     exact all_limb_bounds (load xs) ⟨j,hj42⟩
   obtain ⟨htake_val,hdrop_zero⟩:=limbsVal_take_of_lt vPrev wid hstage_lt
   have htake_b : ∀ d ∈ vPrev.take wid,d < base :=
     fun d hd=>hv_b d (List.mem_of_mem_take hd)
   obtain ⟨hq_len,hq_b,hrem_lt,hq_val,hrem_val,hstep62⟩ :=
     divLimbsDesc_spec (vPrev.take wid) htake_b
   have hdrop_val : limbsVal (vPrev.drop wid)=0:=limbsVal_zero_of_all_zero _ hdrop_zero
   have htake_len : (vPrev.take wid).length=wid:=by
     rw [List.length_take,hv_len]; omega
   have hnext_len : ((divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid).length=41:=by
     rw [List.length_append,hq_len,htake_len,List.length_drop,hv_len]; omega
   have hnext_b : ∀ d ∈ (divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid,d < base:=by
     intro d hd
     rw [List.mem_append] at hd
     rcases hd with h1 | h2
     · exact hq_b d h1
     · exact hv_b d (List.mem_of_mem_drop h2)
   have hnext_val :
       limbsVal ((divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid)=stage (load xs) (j + 1):=by
     rw [limbsVal_append,hdrop_val,Nat.mul_zero,Nat.add_zero,hq_val,htake_val,hv_val]
     rfl
   obtain ⟨hu_len,hu_eq⟩:=unpackFour_spec hrem_lt
   have hrem_stage : (divLimbsDesc (vPrev.take wid)).1=stage (load xs) j % groupRadix:=by
     rw [hrem_val,htake_val,hv_val]
   have hstage_j : stage (load xs) j=stage (load xs) 0 / groupRadix ^ j:=by
     rw [stage_formula (load xs) j,show stage (load xs) 0=(load xs).toNat / 2 ^ 20697 from rfl,
       Nat.div_div_eq_div_mul]
     rfl
   have hg_eq : groupRadix=156 ^ 4:=factors.2.2.1
   change ((divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid).length=41 ∧
     (∀ d ∈ (divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid,d < base) ∧
     limbsVal ((divLimbsDesc (vPrev.take wid)).2 ++ vPrev.drop wid)=stage (load xs) (j + 1) ∧
     (digsPrev ++ unpackFour (divLimbsDesc (vPrev.take wid)).1).length=4 * (j + 1) ∧
     (∀ k < 4 * (j + 1),(digsPrev ++ unpackFour (divLimbsDesc (vPrev.take wid)).1).getD k 0 =
       (stage (load xs) 0 / 156 ^ k) % 156) ∧
     (allPassStepsLt62 (initLimbs (srcWord xs)) j∧divStepsLt62 (vPrev.take wid))
   refine ⟨hnext_len,hnext_b,hnext_val,by rw [List.length_append,hd_len,hu_len]; omega,?_,⟨hsteps,hstep62⟩⟩
   intro k hk
   have hd_len' : digsPrev.length = 4 * j := hd_len
   by_cases hk_prev : k < 4 * j
   · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
       ← List.getD_eq_getElem?_getD]
     exact hd_eq k hk_prev
   · have hm : k - 4 * j < 4 := by omega
     rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hd_len',
       ← List.getD_eq_getElem?_getD,hu_eq (k - 4 * j) hm,hrem_stage,hstage_j]
     have hpow_g : groupRadix ^ j=156 ^ (4 * j):=by rw [hg_eq,← Nat.pow_mul]
     have hpow_k : 156 ^ k=156 ^ (4 * j) * 156 ^ (k - 4 * j):=by
       rw [← Nat.pow_add]; congr 1; omega
     have hdiv_mod : ∀ (x m : Nat),m < 4→ (x % 156 ^ 4 / 156 ^ m) % 156=(x / 156 ^ m) % 156:=by
       intro x m hm'
       have hsplit : 156 ^ 4=156 ^ m * (156 * 156 ^ (3 - m)):=by
         rw [← Nat.pow_succ',← Nat.pow_add]; congr 1; omega
       have hpos1 : 0 < 156 ^ m:=Nat.pow_pos (by decide)
       rw [hsplit,Nat.mod_mul,Nat.add_mul_div_left _ _ hpos1,
         Nat.div_eq_of_lt (Nat.mod_lt _ hpos1),Nat.zero_add,
         Nat.mod_mul_right_mod]
     rw [hg_eq,hdiv_mod _ _ hm,Nat.div_div_eq_div_mul,← Nat.pow_mul,← hpow_k]
private theorem extract_final_trailer (vF : List Nat) (s42 : Nat)
   (hv_len : vF.length=41) (hv_val : limbsVal vF=s42) (hlt60 : s42 < 2 ^ 60) :
   vF.getD 2 0=0∧vF.getD 0 0 + base * vF.getD 1 0=s42:=by
 have hlt2 : limbsVal vF < base ^ 2:=by
   rw [hv_val]
   exact Nat.lt_of_lt_of_le hlt60 (by decide +kernel)
 obtain ⟨htake2,hdrop2⟩:=limbsVal_take_of_lt vF 2 hlt2
 have hv2 : vF.getD 2 0=0:=by
   have hmem : vF.getD 2 0 ∈ vF.drop 2:=by
     have hlen2 : 2 < vF.length:=by omega
     have hget : vF.getD 2 0=vF[2]:=by
       simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen2]
     rw [hget]
     have hdrop_get : (vF.drop 2)[0]'(by rw [List.length_drop]; omega) = vF[2] := by
       simp
     rw [← hdrop_get]
     exact List.getElem_mem _
   exact hdrop2 _ hmem
 have hv01 : vF.getD 0 0 + base * vF.getD 1 0=s42:=by
   match vF with
   | a :: b :: rest =>
     simp only [List.take_succ_cons,List.take_zero,limbsVal,Nat.mul_zero,Nat.add_zero] at htake2
     rw [← hv_val]
     simp only [limbsVal]
     rw [← htake2]
     rfl
   | []=>simp at hv_len
   | [_]=>simp at hv_len
 exact ⟨hv2,hv01⟩
theorem runPasses_final_trailer (xs : List UInt8) (hlen : xs.length=2747) :
  (runPasses (initLimbs (srcWord xs))).1.getD 2 0=0 ∧
  (runPasses (initLimbs (srcWord xs))).1.getD 0 0 +
   base * (runPasses (initLimbs (srcWord xs))).1.getD 1 0=stage (load xs) 42 ∧
  (runPasses (initLimbs (srcWord xs))).2.length=168 ∧
  (∀ k < 168,(runPasses (initLimbs (srcWord xs))).2.getD k 0 =
   (little xs / (2 ^ 20697 * 156 ^ k)) % 156):=by
 have hspec:=runPassesAux_spec xs hlen 42 (Nat.le_refl 42)
 obtain ⟨hv2,hv01⟩:=extract_final_trailer _ _ hspec.1 hspec.2.2.1 (last_quotient (load xs))
 refine ⟨hv2,hv01,hspec.2.2.2.1,fun k hk => ?_⟩
 exact (hspec.2.2.2.2.1 k hk).trans (by
  rw [show stage (load xs) 0=(load xs).toNat / 2 ^ 20697 from rfl,
   load_value xs hlen,Nat.div_div_eq_div_mul])
private theorem decodeFromPasses_none_iff (src : Nat→ Nat) (vFinal hiDigs : List Nat) (s42 : Nat)
   (hv2 : vFinal.getD 2 0=0) (hv01 : vFinal.getD 0 0 + base * vFinal.getD 1 0=s42) :
   decodeFromPasses src vFinal hiDigs=none ↔ side ≤ s42:=by
 unfold decodeFromPasses
 dsimp only
 rw [hv2,hv01]
 by_cases htr : side ≤ s42
 · rw [if_pos (Or.inr htr)]; simp [htr]
 · rw [if_neg (by omega)]; simp [htr]
theorem decodeC_none_iff (xs : List UInt8) :
   decodeC xs=none ↔ decodeBytes xs=none:=by
 by_cases hlen : xs.length=2747
 · obtain ⟨hv2,hv01,_,_⟩:=runPasses_final_trailer xs hlen
   unfold decodeC
   rw [if_neg (by omega)]
   rw [decodeFromPasses_none_iff _ _ _ _ hv2 hv01]
   rw [decodeBytes,if_pos hlen,trailer_failure]
 · simp [decodeC,decodeBytes,hlen]
def radixFold {n r : Nat} (f : Fin n→ Fin r) (tail : Nat) : Nat :=
  match n with
  | 0=>tail
  | k + 1=>(f 0).val + r * radixFold (fun i : Fin k=>f i.succ) tail
def radixSum {n r : Nat} (f : Fin n→ Fin r) : Nat :=
  radixFold f 0
theorem radixFold_eq {n r : Nat} (f : Fin n→ Fin r) (tail : Nat) :
    radixFold f tail=radixSum f + r ^ n * tail:=by
  induction n generalizing tail with
  | zero=>simp [radixFold,radixSum]
  | succ k ih =>
    change (f 0).val + r * radixFold (fun i : Fin k=>f i.succ) tail =
      ((f 0).val + r * radixSum (fun i : Fin k=>f i.succ)) + r ^ (k + 1) * tail
    rw [ih (fun i : Fin k=>f i.succ) tail,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ',
      Nat.add_assoc]
theorem radixSum_lt {n r : Nat} (f : Fin n→ Fin r) :
    radixSum f < r ^ n:=by
  induction n with
  | zero=>simp [radixSum,radixFold]
  | succ k ih =>
    simp only [radixSum,radixFold]
    rw [Nat.pow_succ']
    have h0 : (f 0).val < r:=(f 0).isLt
    have hrest : radixSum (fun i : Fin k=>f i.succ) < r ^ k:=ih _
    have hm : r * (radixSum (fun i : Fin k=>f i.succ) + 1) ≤ r * r ^ k :=
      Nat.mul_le_mul_left r hrest
    rw [Nat.mul_succ,Nat.add_comm (r * _) r] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h0 _) hm
theorem radixSum_digit {n r : Nat} (hr : 0 < r) (f : Fin n→ Fin r) (i : Fin n) :
    (radixSum f / r ^ i.val) % r=(f i).val:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [radixSum,radixFold,Fin.val_zero,Nat.pow_zero,Nat.div_one]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 0).isLt]
    | succ j =>
      simp only [radixSum,radixFold,Fin.val_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt (f 0).isLt,Nat.zero_add]
      exact ih (fun t=>f t.succ) j
def trailerFold (v : CodecValue) : Nat :=
 v.nonces.n0.val + 8 * (
 v.nonces.n1.val + 8 * (
 v.nonces.n2.val + 9 * (
 v.nonces.n3.val + 12 * (
 v.nonces.n4.val + 28 * (
 (v.quot .top).hi.val + 200 * (
 (v.quot .layer0).hi.val + 192 * (
 (v.quot .layer1).hi.val + 165 * (
 (v.quot .layer2).hi.val + 192 * (
 (v.quot .layer3).hi.val + 158 * 0)))))))))
def expectedRank (v : CodecValue) : Nat :=
 v.salt.val + 2 ^ 97 * (
 radixFold (fun i=>(v.chain i).lo) (
 v.stream.toNat + 2 ^ 4128 * (
 (v.quot .top).lo.val + 2 ^ 84 * (
 (v.quot .layer0).lo.val + 2 ^ 104 * (
 (v.quot .layer1).lo.val + 2 ^ 104 * (
 (v.quot .layer2).lo.val + 2 ^ 104 * (
 (v.quot .layer3).lo.val + 2 ^ 104 * (
 radixFold (fun i=>(v.chain i).hi) (
 radixFold v.matched (
 trailerFold v))))))))))
theorem rank_wireView_put (v : CodecValue) :
  rank fields (wireView.put v)=expectedRank v:=rfl
theorem encodeBytes_little (v : CodecValue) :
  little (encodeBytes v)=expectedRank v:=by
 have hlen : (encodeBytes v).length=2747:=length_encodeBytes v
 have h1 : little (encodeBytes v)=(load (encodeBytes v)).toNat:=(load_value _ hlen).symm
 rw [h1,encodeBytes,load_emit,encode,write]
 change (BitVec.ofNat width (rank fields (wireView.put v))).toNat=expectedRank v
 rw [BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (rank_lt fields _) capacity.2.2.2),rank_wireView_put]
def lowPart (v : CodecValue) : Nat :=
 v.salt.val
 + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo)
 + 2 ^ 16069 * v.stream.toNat
 + 2 ^ 20197 * (v.quot .top).lo.val
 + 2 ^ 20281 * (v.quot .layer0).lo.val
 + 2 ^ 20385 * (v.quot .layer1).lo.val
 + 2 ^ 20489 * (v.quot .layer2).lo.val
 + 2 ^ 20593 * (v.quot .layer3).lo.val
def highPart (v : CodecValue) : Nat :=
 radixSum (fun i=>(v.chain i).hi)
 + 156 ^ 132 * radixSum v.matched
 + 156 ^ 168 * trailerFold v
theorem add_mul_lt {a b p q : Nat} (ha : a < p) (hb : b < q) : a + p * b < p * q:=by
  have hm : p * (b + 1) ≤ p * q:=Nat.mul_le_mul_left p hb
  rw [Nat.mul_succ,Nat.add_comm (p * b) p] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (p * b)) hm
theorem expectedRank_split (v : CodecValue) :
  expectedRank v=lowPart v + 2 ^ 20697 * highPart v:=by
 unfold expectedRank lowPart highPart
 rw [radixFold_eq (fun i=>(v.chain i).lo),
  radixFold_eq (fun i=>(v.chain i).hi),
  radixFold_eq v.matched]
 have hp1 : (2 ^ 121) ^ 132=2 ^ 15972:=by rw [← Nat.pow_mul]
 have hp2 : 2 ^ 97 * 2 ^ 15972=2 ^ 16069:=by rw [← Nat.pow_add]
 have hp3 : 2 ^ 16069 * 2 ^ 4128=2 ^ 20197:=by rw [← Nat.pow_add]
 have hp4 : 2 ^ 20197 * 2 ^ 84=2 ^ 20281:=by rw [← Nat.pow_add]
 have hp5 : 2 ^ 20281 * 2 ^ 104=2 ^ 20385:=by rw [← Nat.pow_add]
 have hp6 : 2 ^ 20385 * 2 ^ 104=2 ^ 20489:=by rw [← Nat.pow_add]
 have hp7 : 2 ^ 20489 * 2 ^ 104=2 ^ 20593:=by rw [← Nat.pow_add]
 have hp8 : 2 ^ 20593 * 2 ^ 104=2 ^ 20697:=by rw [← Nat.pow_add]
 have hp9 : 156 ^ 132 * 156 ^ 36=156 ^ 168:=by rw [← Nat.pow_add]
 rw [hp1]
 simp only [Nat.mul_add,← Nat.mul_assoc,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,Nat.add_assoc]
theorem lowPart_lt (v : CodecValue) : lowPart v < 2 ^ 20697:=by
 unfold lowPart
 have h0 : v.salt.val < 2 ^ 97:=v.salt.isLt
 have h1 : radixSum (fun i=>(v.chain i).lo) < 2 ^ 15972:=by
  simpa [← Nat.pow_mul] using radixSum_lt (fun i=>(v.chain i).lo)
 have h2 : v.stream.toNat < 2 ^ 4128:=v.stream.isLt
 have h3 : (v.quot .top).lo.val < 2 ^ 84:=(v.quot .top).lo.isLt
 have h4 : (v.quot .layer0).lo.val < 2 ^ 104:=(v.quot .layer0).lo.isLt
 have h5 : (v.quot .layer1).lo.val < 2 ^ 104:=(v.quot .layer1).lo.isLt
 have h6 : (v.quot .layer2).lo.val < 2 ^ 104:=(v.quot .layer2).lo.isLt
 have h7 : (v.quot .layer3).lo.val < 2 ^ 104:=(v.quot .layer3).lo.isLt
 have s1 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) < 2 ^ 16069:=by
  rw [show 2 ^ 16069=2 ^ 97 * 2 ^ 15972 by rw [← Nat.pow_add]]; exact add_mul_lt h0 h1
 have s2 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat < 2 ^ 20197:=by
  rw [show 2 ^ 20197=2 ^ 16069 * 2 ^ 4128 by rw [← Nat.pow_add]]; exact add_mul_lt s1 h2
 have s3 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
   + 2 ^ 20197 * (v.quot .top).lo.val < 2 ^ 20281:=by
  rw [show 2 ^ 20281=2 ^ 20197 * 2 ^ 84 by rw [← Nat.pow_add]]; exact add_mul_lt s2 h3
 have s4 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
   + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val < 2 ^ 20385:=by
  rw [show 2 ^ 20385=2 ^ 20281 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt s3 h4
 have s5 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
   + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val
   + 2 ^ 20385 * (v.quot .layer1).lo.val < 2 ^ 20489:=by
  rw [show 2 ^ 20489=2 ^ 20385 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt s4 h5
 have s6 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
   + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val
   + 2 ^ 20385 * (v.quot .layer1).lo.val + 2 ^ 20489 * (v.quot .layer2).lo.val < 2 ^ 20593:=by
  rw [show 2 ^ 20593=2 ^ 20489 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt s5 h6
 rw [show 2 ^ 20697=2 ^ 20593 * 2 ^ 104 by rw [← Nat.pow_add]]
 exact add_mul_lt s6 h7
theorem div_mod_add_mul {a b r : Nat} (ha : a < r) :
    (a + r * b) % r=a∧(a + r * b) / r=b :=
  ⟨(Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt ha),
   by rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,Nat.zero_add]⟩
theorem trailerFold_lt (v : CodecValue) : trailerFold v < side:=by
 unfold trailerFold
 have h9 : (v.quot .layer3).hi.val + 158 * 0 < 158:=by
  have : (v.quot .layer3).hi.val < 158:=(v.quot .layer3).hi.isLt; omega
 have h8:=add_mul_lt (show (v.quot .layer2).hi.val < 192 from (v.quot .layer2).hi.isLt) h9
 have h7:=add_mul_lt (show (v.quot .layer1).hi.val < 165 from (v.quot .layer1).hi.isLt) h8
 have h6:=add_mul_lt (show (v.quot .layer0).hi.val < 192 from (v.quot .layer0).hi.isLt) h7
 have h5:=add_mul_lt (show (v.quot .top).hi.val < 200 from (v.quot .top).hi.isLt) h6
 have h4:=add_mul_lt v.nonces.n4.isLt h5
 have h3:=add_mul_lt v.nonces.n3.isLt h4
 have h2:=add_mul_lt v.nonces.n2.isLt h3
 have h1:=add_mul_lt v.nonces.n1.isLt h2
 have h0:=add_mul_lt v.nonces.n0.isLt h1
 exact h0
theorem slice_pow2 {p w a x b : Nat} (ha : a < 2 ^ p) (hx : x < 2 ^ w) :
    ((a + 2 ^ p * (x + 2 ^ w * b)) / 2 ^ p) % 2 ^ w=x:=by
  have hp : 0 < 2 ^ p:=Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
theorem subslice_pow2 {n p w s k x : Nat} (h : (n / 2 ^ p) % 2 ^ w=x) (hsk : s + k ≤ w) :
    (n / 2 ^ (p + s)) % 2 ^ k=(x / 2 ^ s) % 2 ^ k:=by
  have h1 : (n / 2 ^ p) % 2 ^ w / 2 ^ s % 2 ^ k=(n / 2 ^ (p + s)) % 2 ^ k:=by
    have hsplit : 2 ^ w=2 ^ s * (2 ^ k * 2 ^ (w - s - k)):=by
      rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega
    have hps : 0 < 2 ^ s:=Nat.pow_pos (by decide)
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul,hsplit,Nat.mod_mul,
      Nat.add_mul_div_left _ _ hps,Nat.div_eq_of_lt (Nat.mod_lt _ hps),Nat.zero_add,
      Nat.mod_mul_right_mod]
  rw [← h1,h]
theorem pow_split_idx {r n : Nat} (i : Fin n) :
    r ^ n=r ^ i.val * (r * r ^ (n - 1 - i.val)):=by
  rw [← Nat.pow_succ',← Nat.pow_add]
  congr 1
  have:=i.isLt
  omega
theorem expectedRank_fields (v : CodecValue) :
   expectedRank v % 2 ^ 97=v.salt.val ∧
   (∀ i : Fin 132,(expectedRank v / 2 ^ (97 + 121 * i.val)) % 2 ^ 121=(v.chain i).lo.val) ∧
   (expectedRank v / 2 ^ 16069) % 2 ^ 4128=v.stream.toNat ∧
   (expectedRank v / 2 ^ 20197) % 2 ^ 84=(v.quot .top).lo.val ∧
   (expectedRank v / 2 ^ 20281) % 2 ^ 104=(v.quot .layer0).lo.val ∧
   (expectedRank v / 2 ^ 20385) % 2 ^ 104=(v.quot .layer1).lo.val ∧
   (expectedRank v / 2 ^ 20489) % 2 ^ 104=(v.quot .layer2).lo.val ∧
   (expectedRank v / 2 ^ 20593) % 2 ^ 104=(v.quot .layer3).lo.val ∧
   (∀ i : Fin 132,(expectedRank v / (2 ^ 20697 * 156 ^ i.val)) % 156=(v.chain i).hi.val) ∧
   (∀ i : Fin 36,(expectedRank v / (2 ^ 20697 * 156 ^ (132 + i.val))) % 156=(v.matched i).val) ∧
   expectedRank v / (2 ^ 20697 * 156 ^ 168)=trailerFold v:=by
 have hsplit:=expectedRank_split v
 have hlow_lt:=lowPart_lt v
 have h0:=v.salt.isLt
 have h1 : radixSum (fun i=>(v.chain i).lo) < 2 ^ 15972:=by
   simpa [← Nat.pow_mul] using radixSum_lt (fun i=>(v.chain i).lo)
 have h2:=v.stream.isLt
 have h3:=(v.quot .top).lo.isLt
 have h4:=(v.quot .layer0).lo.isLt
 have h5:=(v.quot .layer1).lo.isLt
 have h6:=(v.quot .layer2).lo.isLt
 have h7:=(v.quot .layer3).lo.isLt
 have hhi_chain : radixSum (fun i=>(v.chain i).hi) < 156 ^ 132 :=
   radixSum_lt (fun i=>(v.chain i).hi)
 have hhi_match : radixSum v.matched < 156 ^ 36 :=
   radixSum_lt v.matched
 have hhigh : expectedRank v / 2 ^ 20697=highPart v:=by
   rw [hsplit,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hlow_lt,Nat.zero_add]
 have hs_salt : expectedRank v % 2 ^ 97=v.salt.val:=by
   unfold expectedRank
   rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
 have hs_chains : (expectedRank v / 2 ^ 97) % 2 ^ 15972=radixSum (fun i=>(v.chain i).lo):=by
   unfold expectedRank
   rw [radixFold_eq (fun i=>(v.chain i).lo),show (2 ^ 121) ^ 132=2 ^ 15972 by rw [← Nat.pow_mul]]
   exact slice_pow2 h0 h1
 have hs_chain_i : ∀ i : Fin 132,(expectedRank v / 2 ^ (97 + 121 * i.val)) % 2 ^ 121=(v.chain i).lo.val:=by
   intro i
   have hsub:=subslice_pow2 hs_chains (s:=121 * i.val) (k:=121) (by omega)
   rw [hsub]
   have hpow : 2 ^ (121 * i.val)=(2 ^ 121) ^ i.val:=by rw [← Nat.pow_mul]
   rw [hpow]
   exact radixSum_digit (by decide : 0 < 2 ^ 121) (fun j=>(v.chain j).lo) i
 have hpref1 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) < 2 ^ 16069:=by
   rw [show 2 ^ 16069=2 ^ 97 * 2 ^ 15972 by rw [← Nat.pow_add]]; exact add_mul_lt h0 h1
 have hpref2 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat < 2 ^ 20197:=by
   rw [show 2 ^ 20197=2 ^ 16069 * 2 ^ 4128 by rw [← Nat.pow_add]]; exact add_mul_lt hpref1 h2
 have hpref3 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
     + 2 ^ 20197 * (v.quot .top).lo.val < 2 ^ 20281:=by
   rw [show 2 ^ 20281=2 ^ 20197 * 2 ^ 84 by rw [← Nat.pow_add]]; exact add_mul_lt hpref2 h3
 have hpref4 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
     + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val < 2 ^ 20385:=by
   rw [show 2 ^ 20385=2 ^ 20281 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt hpref3 h4
 have hpref5 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
     + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val
     + 2 ^ 20385 * (v.quot .layer1).lo.val < 2 ^ 20489:=by
   rw [show 2 ^ 20489=2 ^ 20385 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt hpref4 h5
 have hpref6 : v.salt.val + 2 ^ 97 * radixSum (fun i=>(v.chain i).lo) + 2 ^ 16069 * v.stream.toNat
     + 2 ^ 20197 * (v.quot .top).lo.val + 2 ^ 20281 * (v.quot .layer0).lo.val
     + 2 ^ 20385 * (v.quot .layer1).lo.val + 2 ^ 20489 * (v.quot .layer2).lo.val < 2 ^ 20593:=by
   rw [show 2 ^ 20593=2 ^ 20489 * 2 ^ 104 by rw [← Nat.pow_add]]; exact add_mul_lt hpref5 h6
 have htail_div (p w a x b : Nat) (ha : a < 2 ^ p) (hx : x < 2 ^ w)
     (heq : expectedRank v=a + 2 ^ p * (x + 2 ^ w * b)) :
     (expectedRank v / 2 ^ p) % 2 ^ w=x:=by
   rw [heq]; exact slice_pow2 ha hx
 have hs_stream : (expectedRank v / 2 ^ 16069) % 2 ^ 4128=v.stream.toNat:=by
   let b := (v.quot .top).lo.val + 2 ^ 84 * (v.quot .layer0).lo.val
     + 2 ^ 188 * (v.quot .layer1).lo.val + 2 ^ 292 * (v.quot .layer2).lo.val
     + 2 ^ 396 * (v.quot .layer3).lo.val + 2 ^ 500 * highPart v
   apply htail_div 16069 4128 _ _ b hpref1 h2
   rw [hsplit]; unfold lowPart; dsimp only [b]
   have hp3 : 2 ^ 16069 * 2 ^ 4128=2 ^ 20197:=by rw [← Nat.pow_add]
   have hp4 : 2 ^ 20197 * 2 ^ 84=2 ^ 20281:=by rw [← Nat.pow_add]
   have hp5 : 2 ^ 20197 * 2 ^ 188=2 ^ 20385:=by rw [← Nat.pow_add]
   have hp6 : 2 ^ 20197 * 2 ^ 292=2 ^ 20489:=by rw [← Nat.pow_add]
   have hp7 : 2 ^ 20197 * 2 ^ 396=2 ^ 20593:=by rw [← Nat.pow_add]
   have hp8 : 2 ^ 20197 * 2 ^ 500=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp3,hp4,hp5,hp6,hp7,hp8,Nat.add_assoc]
 have hs_q0 : (expectedRank v / 2 ^ 20197) % 2 ^ 84=(v.quot .top).lo.val:=by
   let b := (v.quot .layer0).lo.val + 2 ^ 104 * (v.quot .layer1).lo.val
     + 2 ^ 208 * (v.quot .layer2).lo.val + 2 ^ 312 * (v.quot .layer3).lo.val
     + 2 ^ 416 * highPart v
   apply htail_div 20197 84 _ _ b hpref2 h3
   rw [hsplit]; unfold lowPart; dsimp only [b]
   have hp4 : 2 ^ 20197 * 2 ^ 84=2 ^ 20281:=by rw [← Nat.pow_add]
   have hp5 : 2 ^ 20281 * 2 ^ 104=2 ^ 20385:=by rw [← Nat.pow_add]
   have hp6 : 2 ^ 20281 * 2 ^ 208=2 ^ 20489:=by rw [← Nat.pow_add]
   have hp7 : 2 ^ 20281 * 2 ^ 312=2 ^ 20593:=by rw [← Nat.pow_add]
   have hp8 : 2 ^ 20281 * 2 ^ 416=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp4,hp5,hp6,hp7,hp8,Nat.add_assoc]
 have hs_q1 : (expectedRank v / 2 ^ 20281) % 2 ^ 104=(v.quot .layer0).lo.val:=by
   let b := (v.quot .layer1).lo.val + 2 ^ 104 * (v.quot .layer2).lo.val
     + 2 ^ 208 * (v.quot .layer3).lo.val + 2 ^ 312 * highPart v
   apply htail_div 20281 104 _ _ b hpref3 h4
   rw [hsplit]; unfold lowPart; dsimp only [b]
   have hp5 : 2 ^ 20281 * 2 ^ 104=2 ^ 20385:=by rw [← Nat.pow_add]
   have hp6 : 2 ^ 20385 * 2 ^ 104=2 ^ 20489:=by rw [← Nat.pow_add]
   have hp7 : 2 ^ 20385 * 2 ^ 208=2 ^ 20593:=by rw [← Nat.pow_add]
   have hp8 : 2 ^ 20385 * 2 ^ 312=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp5,hp6,hp7,hp8,Nat.add_assoc]
 have hs_q2 : (expectedRank v / 2 ^ 20385) % 2 ^ 104=(v.quot .layer1).lo.val:=by
   let b := (v.quot .layer2).lo.val + 2 ^ 104 * (v.quot .layer3).lo.val
     + 2 ^ 208 * highPart v
   apply htail_div 20385 104 _ _ b hpref4 h5
   rw [hsplit]; unfold lowPart; dsimp only [b]
   have hp6 : 2 ^ 20385 * 2 ^ 104=2 ^ 20489:=by rw [← Nat.pow_add]
   have hp7 : 2 ^ 20489 * 2 ^ 104=2 ^ 20593:=by rw [← Nat.pow_add]
   have hp8 : 2 ^ 20489 * 2 ^ 208=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp6,hp7,hp8,Nat.add_assoc]
 have hs_q3 : (expectedRank v / 2 ^ 20489) % 2 ^ 104=(v.quot .layer2).lo.val:=by
   let b:=(v.quot .layer3).lo.val + 2 ^ 104 * highPart v
   apply htail_div 20489 104 _ _ b hpref5 h6
   rw [hsplit]; unfold lowPart; dsimp only [b]
   have hp7 : 2 ^ 20489 * 2 ^ 104=2 ^ 20593:=by rw [← Nat.pow_add]
   have hp8 : 2 ^ 20593 * 2 ^ 104=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp7,hp8,Nat.add_assoc]
 have hs_q4 : (expectedRank v / 2 ^ 20593) % 2 ^ 104=(v.quot .layer3).lo.val:=by
   apply htail_div 20593 104 _ _ (highPart v) hpref6 h7
   rw [hsplit]; unfold lowPart
   have hp8 : 2 ^ 20593 * 2 ^ 104=2 ^ 20697:=by rw [← Nat.pow_add]
   simp only [Nat.mul_add,← Nat.mul_assoc,hp8,Nat.add_assoc]
 have hs_hi_chain : ∀ i : Fin 132,(expectedRank v / (2 ^ 20697 * 156 ^ i.val)) % 156=(v.chain i).hi.val:=by
   intro i
   rw [← Nat.div_div_eq_div_mul,hhigh]
   unfold highPart
   have hpow1 : 156 ^ 132=156 ^ i.val * (156 * 156 ^ (132 - 1 - i.val)):=pow_split_idx i
   have hpow2 : 156 ^ 168=156 ^ 132 * 156 ^ 36:=by rw [← Nat.pow_add]
   rw [hpow2,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,hpow1,Nat.mul_assoc,
     Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
     Nat.mul_assoc,Nat.add_mul_mod_self_left]
   exact radixSum_digit (by decide : 0 < 156) (fun j=>(v.chain j).hi) i
 have hs_hi_match : ∀ i : Fin 36,(expectedRank v / (2 ^ 20697 * 156 ^ (132 + i.val))) % 156=(v.matched i).val:=by
   intro i
   rw [← Nat.div_div_eq_div_mul,hhigh,Nat.pow_add,← Nat.div_div_eq_div_mul]
   unfold highPart
   have hpow2 : 156 ^ 168=156 ^ 132 * 156 ^ 36:=by rw [← Nat.pow_add]
   rw [hpow2,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,
     Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
     Nat.div_eq_of_lt hhi_chain,Nat.zero_add]
   have hpow3 : 156 ^ 36=156 ^ i.val * (156 * 156 ^ (36 - 1 - i.val)):=pow_split_idx i
   rw [hpow3, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
     Nat.mul_assoc,Nat.add_mul_mod_self_left]
   exact radixSum_digit (by decide : 0 < 156) v.matched i
 have hs_trailer : expectedRank v / (2 ^ 20697 * 156 ^ 168)=trailerFold v:=by
   rw [← Nat.div_div_eq_div_mul,hhigh]
   unfold highPart
   have h168 : radixSum (fun i=>(v.chain i).hi) + 156 ^ 132 * radixSum v.matched < 156 ^ 168:=by
     rw [show 156 ^ 168=156 ^ 132 * 156 ^ 36 by rw [← Nat.pow_add]]
     exact add_mul_lt hhi_chain hhi_match
   rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt h168,Nat.zero_add]
 exact ⟨hs_salt,hs_chain_i,hs_stream,hs_q0,hs_q1,hs_q2,hs_q3,hs_q4,
   hs_hi_chain,hs_hi_match,hs_trailer⟩
private theorem chain_hi_u64_eq (x : UInt64) (lo121 h : Nat)
   (hlo : lo121 < 2 ^ 121) (hh : h < 156) (hx : x.toNat=lo121 / 2 ^ 64) :
   (x ||| ((UInt64.ofNat h &&& 0x7F) <<< 57)) =
     UInt64.ofNat (lo121 / 2 ^ 64 + h % 128 * 2 ^ 57):=by
 apply uint64_ext
 have hx_lt : x.toNat < 2 ^ 57:=by omega
 have h7f : (UInt64.ofNat h &&& 0x7F).toNat=h % 128:=by
   rw [UInt64.toNat_and, uint64_ofNat_toNat (by omega),
     show (0x7F : UInt64).toNat=2 ^ 7 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
 change (x ||| ((UInt64.ofNat h &&& 0x7F) <<< UInt64.ofNat 57)).toNat=_
 rw [uint64_or_shiftLeft (by decide : 57 < 64) hx_lt (by rw [h7f]; omega),
   hx,h7f,uint64_ofNat_toNat (by omega)]
private theorem quot_hi_u64_eq (x : UInt64) (k loVal hiVal : Nat)
   (hk8 : k + 8 ≤ 64) (hlo_lt : loVal / 2 ^ 64 < 2 ^ k) (hhi_lt : hiVal < 256)
   (hx : x.toNat=loVal / 2 ^ 64) :
   (x ||| (UInt64.ofNat hiVal <<< UInt64.ofNat k)) =
     UInt64.ofNat (loVal / 2 ^ 64 + hiVal * 2 ^ k):=by
 apply uint64_ext
 have hk : k < 64:=by omega
 have h8 : 8 ≤ 64 - k:=by omega
 have hpow8 : 256 ≤ 2 ^ (64 - k) :=
   Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) h8)
 have hhi_lt_rem : hiVal < 2 ^ (64 - k):=Nat.lt_of_lt_of_le hhi_lt hpow8
 have hhi_u64 : (UInt64.ofNat hiVal).toNat=hiVal :=
   uint64_ofNat_toNat (Nat.lt_of_lt_of_le hhi_lt_rem (Nat.pow_le_pow_right (by decide) (by omega)))
 have hfit2 : loVal / 2 ^ 64 + hiVal * 2 ^ k < 2 ^ 64:=by
   have hmul : loVal / 2 ^ 64 + 2 ^ k * hiVal < 2 ^ k * 256:=add_mul_lt hlo_lt hhi_lt
   rw [Nat.mul_comm (2 ^ k) hiVal] at hmul
   have hle : 2 ^ k * 256 ≤ 2 ^ 64:=by
     calc 2 ^ k * 256 = 2 ^ k * 2 ^ 8 := by rfl
       _=2 ^ (k + 8):=(Nat.pow_add 2 k 8).symm
       _ ≤ 2 ^ 64:=Nat.pow_le_pow_right (by decide) hk8
   exact Nat.lt_of_lt_of_le hmul hle
 rw [uint64_or_shiftLeft hk (by rw [hx]; exact hlo_lt) (by rw [hhi_u64]; exact hhi_lt_rem),
   hx,hhi_u64,uint64_ofNat_toNat hfit2]
private theorem getU64_mask_of_little (xs : List UInt8) (n bp k : Nat)
  (hlit : little xs=n) (hk : k < 64) :
  (getU64 (srcWord xs) bp &&& mask64 (OfNat.ofNat k)).toNat=(n / 2 ^ bp) % 2 ^ k:=by
 change (getU64 (srcWord xs) bp &&& mask64 (UInt64.ofNat k)).toNat=_
 rw [uint64_and_mask64 _ hk,getU64_toNat,hlit,
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt hk))]
theorem nodeABI_ext {a b : NodeABI}
    (hlo : a.lo=b.lo) (hhi : a.hi=b.hi) (htop : a.top=b.top) : a=b:=by
  cases a; cases b; cases hlo; cases hhi; cases htop; rfl
private theorem decodeFromPasses_of_little (v : CodecValue) (xs : List UInt8)
   (vFinal hiDigs : List Nat)
   (hlit : little xs=expectedRank v)
   (hv2 : vFinal.getD 2 0=0)
   (hv01 : vFinal.getD 0 0 + base * vFinal.getD 1 0=trailerFold v)
   (hdigs : ∀ k < 168,hiDigs.getD k 0=(expectedRank v / (2 ^ 20697 * 156 ^ k)) % 156) :
   decodeFromPasses (srcWord xs) vFinal hiDigs=some (toWireABI v):=by
 obtain ⟨hs_salt,hs_chain_i,hs_stream,hs_q0,hs_q1,hs_q2,hs_q3,hs_q4,
   hs_hi_chain,hs_hi_match,_⟩:=expectedRank_fields v
 have htr_lt : trailerFold v < side:=trailerFold_lt v
 have hpeel :
     trailerFold v % 8=v.nonces.n0.val ∧
     (trailerFold v / 8) % 8=v.nonces.n1.val ∧
     (trailerFold v / 8 / 8) % 9=v.nonces.n2.val ∧
     (trailerFold v / 8 / 8 / 9) % 12=v.nonces.n3.val ∧
     (trailerFold v / 8 / 8 / 9 / 12) % 28=v.nonces.n4.val ∧
     (trailerFold v / 8 / 8 / 9 / 12 / 28) % 200=(v.quot .top).hi.val ∧
     (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200) % 192=(v.quot .layer0).hi.val ∧
     (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192) % 165=(v.quot .layer1).hi.val ∧
     (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192 / 165) % 192=(v.quot .layer2).hi.val ∧
     (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192 / 165 / 192)=(v.quot .layer3).hi.val:=by
   unfold trailerFold
   obtain ⟨m0,d0⟩:=div_mod_add_mul v.nonces.n0.isLt
   obtain ⟨m1,d1⟩:=div_mod_add_mul v.nonces.n1.isLt
   obtain ⟨m2,d2⟩:=div_mod_add_mul v.nonces.n2.isLt
   obtain ⟨m3,d3⟩:=div_mod_add_mul v.nonces.n3.isLt
   obtain ⟨m4,d4⟩:=div_mod_add_mul v.nonces.n4.isLt
   obtain ⟨m5,d5⟩:=div_mod_add_mul (show (v.quot .top).hi.val < 200 from (v.quot .top).hi.isLt)
   obtain ⟨m6,d6⟩:=div_mod_add_mul (show (v.quot .layer0).hi.val < 192 from (v.quot .layer0).hi.isLt)
   obtain ⟨m7,d7⟩:=div_mod_add_mul (show (v.quot .layer1).hi.val < 165 from (v.quot .layer1).hi.isLt)
   obtain ⟨m8,d8⟩:=div_mod_add_mul (show (v.quot .layer2).hi.val < 192 from (v.quot .layer2).hi.isLt)
   refine ⟨m0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · rw [d0]; exact m1
   · rw [d0,d1]; exact m2
   · rw [d0,d1,d2]; exact m3
   · rw [d0,d1,d2,d3]; exact m4
   · rw [d0,d1,d2,d3,d4]; exact m5
   · rw [d0,d1,d2,d3,d4,d5]; exact m6
   · rw [d0,d1,d2,d3,d4,d5,d6]; exact m7
   · rw [d0,d1,d2,d3,d4,d5,d6,d7]; exact m8
   · rw [d0,d1,d2,d3,d4,d5,d6,d7,d8]; simp
 have hget : ∀ bp,(getU64 (srcWord xs) bp).toNat=(expectedRank v / 2 ^ bp) % 2 ^ 64:=by
   intro bp; rw [getU64_toNat,hlit]
 have hget_mask : ∀ bp k,k < 64→
     (getU64 (srcWord xs) bp &&& mask64 (OfNat.ofNat k)).toNat=(expectedRank v / 2 ^ bp) % 2 ^ k :=
   fun bp k hk=>getU64_mask_of_little xs (expectedRank v) bp k hlit hk
 have hcond : ¬ (0 ≠ 0∨trailerFold v ≥ side):=by
   rintro (h | h)
   · exact h rfl
   · exact Nat.not_lt_of_ge h htr_lt
 have h2p64_pos : 0 < 2 ^ 64:=Nat.pow_pos (by decide)
 have h256_le_64 : 256 ≤ 2 ^ 64 :=
   Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 64))
 unfold decodeFromPasses
 dsimp only
 rw [hv2,hv01,if_neg hcond]
 apply congrArg some
 apply WireABI.ext
 ·
   dsimp only [toWireABI]
   apply uint64_ext
   rw [hget 0,Nat.pow_zero,Nat.div_one,
     show expectedRank v % 2 ^ 64=v.salt.val % 2 ^ 64 by
       rw [← hs_salt,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))],
     uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
 ·
   dsimp only [toWireABI]
   apply uint64_ext
   have hs_salt0 : (expectedRank v / 2 ^ 0) % 2 ^ 97=v.salt.val:=by
     rw [Nat.pow_zero,Nat.div_one]; exact hs_salt
   have hsub:=subslice_pow2 hs_salt0 (s:=64) (k:=33) (by decide)
   rw [hget_mask 64 33 (by decide),show (64 : Nat)=0 + 64 by decide,hsub]
   have hdiv_lt : v.salt.val / 2 ^ 64 < 2 ^ 33:=by
     have hs:=v.salt.isLt
     exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hs)
   rw [Nat.mod_eq_of_lt hdiv_lt,
     uint64_ofNat_toNat (Nat.lt_trans hdiv_lt (Nat.pow_lt_pow_right (by decide) (by decide)))]
 ·
   funext i
   dsimp only [toWireABI]
   have hlo_i:=hs_chain_i i
   have hhi_i : hiDigs.getD i.val 0=(v.chain i).hi.val:=by
     rw [hdigs i.val (Nat.lt_trans i.isLt (by decide)),hs_hi_chain i]
   have hci_lo : (v.chain i).lo.val < 2 ^ 121:=(v.chain i).lo.isLt
   have hci_hi : (v.chain i).hi.val < 156:=(v.chain i).hi.isLt
   have hci_hi_64 : (v.chain i).hi.val < 2 ^ 64 :=
     Nat.lt_of_lt_of_le (Nat.lt_trans hci_hi (by decide : 156 < 256)) h256_le_64
   apply nodeABI_ext
   ·
     dsimp only
     apply uint64_ext
     have hsub:=subslice_pow2 hlo_i (s:=0) (k:=64) (by decide)
     rw [hget (97 + 121 * i.val), show 97 + 121 * i.val = 97 + 121 * i.val + 0 by exact (Nat.add_zero _).symm,
       hsub,Nat.pow_zero,Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   ·
     dsimp only
     have hsub:=subslice_pow2 hlo_i (s:=64) (k:=57) (by decide)
     have hdiv_lt : (v.chain i).lo.val / 2 ^ 64 < 2 ^ 57 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hci_lo)
     have hmid : (getU64 (srcWord xs) (97 + 121 * i.val + 64) &&& mask64 57).toNat =
         (v.chain i).lo.val / 2 ^ 64:=by
       rw [hget_mask _ 57 (by decide),hsub,Nat.mod_eq_of_lt hdiv_lt]
     rw [hhi_i]
     exact chain_hi_u64_eq _ (v.chain i).lo.val (v.chain i).hi.val hci_lo hci_hi hmid
   ·
     dsimp only
     apply uint64_ext
     change (UInt64.ofNat (hiDigs.getD i.val 0) >>> UInt64.ofNat 7).toNat =
       (UInt64.ofNat ((v.chain i).hi.val / 128)).toNat
     rw [uint64_shiftRight_toNat _ (by decide : 7 < 64), hhi_i,
       uint64_ofNat_toNat hci_hi_64,
       uint64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hci_hi_64)]
 ·
   funext w
   dsimp only [toWireABI]
   by_cases hw64 : w.val < 64
   · rw [if_pos hw64, if_pos (Nat.lt_trans hw64 (by decide))]
     apply uint64_ext
     have hsub:=subslice_pow2 hs_stream (s:=64 * w.val) (k:=64) (by
       have : 64 * w.val + 64 ≤ 64 * 64:=by
         have:=Nat.mul_le_mul_left 64 (Nat.succ_le_of_lt hw64)
         rwa [Nat.mul_succ] at this
       exact Nat.le_trans this (by decide))
     rw [hget _,hsub,uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   · by_cases hweq : w.val=64
     · rw [if_neg hw64, if_pos hweq, if_pos (by rw [hweq]; decide), hweq]
       apply uint64_ext
       have hsub:=subslice_pow2 hs_stream (s:=64 * 64) (k:=32) (by decide)
       rw [hget_mask 20165 32 (by decide),show (20165 : Nat)=16069 + 64 * 64 by decide,hsub]
       have hst_lt : v.stream.toNat / 2 ^ (64 * 64) < 2 ^ 32 :=
         Nat.div_lt_of_lt_mul (by
           rw [← Nat.pow_add,show 64 * 64 + 32=4128 by decide]
           exact v.stream.isLt)
       have hst_64 : v.stream.toNat / 2 ^ (64 * 64) < 2 ^ 64 :=
         Nat.lt_of_lt_of_le hst_lt (Nat.pow_le_pow_right (by decide) (by decide))
       rw [Nat.mod_eq_of_lt hst_lt,Nat.mod_eq_of_lt hst_64,uint64_ofNat_toNat hst_64]
     · rw [if_neg hw64,if_neg hweq,
         if_neg (by have:=w.isLt; exact fun h=>hw64 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hweq))]
 ·
   funext i
   dsimp only [toWireABI]
   apply uint8_ext
   have hm_i : hiDigs.getD (132 + i.val) 0=(v.matched i).val:=by
     rw [hdigs (132 + i.val) (Nat.add_lt_add_left i.isLt 132),hs_hi_match i]
   rw [hm_i]
 ·
   funext k
   rcases k with ⟨k,hk⟩
   match k with
   | 0=>apply uint8_ext; change (UInt8.ofNat (trailerFold v % 8)).toNat=(UInt8.ofNat v.nonces.n0.val).toNat; rw [hpeel.1]
   | 1=>apply uint8_ext; change (UInt8.ofNat (trailerFold v / 8 % 8)).toNat=(UInt8.ofNat v.nonces.n1.val).toNat; rw [hpeel.2.1]
   | 2=>apply uint8_ext; change (UInt8.ofNat (trailerFold v / 8 / 8 % 9)).toNat=(UInt8.ofNat v.nonces.n2.val).toNat; rw [hpeel.2.2.1]
   | 3=>apply uint8_ext; change (UInt8.ofNat (trailerFold v / 8 / 8 / 9 % 12)).toNat=(UInt8.ofNat v.nonces.n3.val).toNat; rw [hpeel.2.2.2.1]
   | 4=>apply uint8_ext; change (UInt8.ofNat (trailerFold v / 8 / 8 / 9 / 12 % 28)).toNat=(UInt8.ofNat v.nonces.n4.val).toNat; rw [hpeel.2.2.2.2.1]
   | _ + 5=>omega
 ·
   funext k
   rcases k with ⟨k,hk⟩
   match k with
   | 0 =>
     apply uint64_ext
     have hsub:=subslice_pow2 hs_q0 (s:=0) (k:=64) (by decide)
     change (getU64 (srcWord xs) 20197).toNat=(UInt64.ofNat ((v.quot .top).lo.val % 2 ^ 64)).toNat
     rw [hget 20197, show (20197 : Nat) = 20197 + 0 by decide, hsub, Nat.pow_zero, Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   | 1 =>
     apply uint64_ext
     have hsub:=subslice_pow2 hs_q1 (s:=0) (k:=64) (by decide)
     change (getU64 (srcWord xs) 20281).toNat=(UInt64.ofNat ((v.quot .layer0).lo.val % 2 ^ 64)).toNat
     rw [hget 20281, show (20281 : Nat) = 20281 + 0 by decide, hsub, Nat.pow_zero, Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   | 2 =>
     apply uint64_ext
     have hsub:=subslice_pow2 hs_q2 (s:=0) (k:=64) (by decide)
     change (getU64 (srcWord xs) 20385).toNat=(UInt64.ofNat ((v.quot .layer1).lo.val % 2 ^ 64)).toNat
     rw [hget 20385, show (20385 : Nat) = 20385 + 0 by decide, hsub, Nat.pow_zero, Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   | 3 =>
     apply uint64_ext
     have hsub:=subslice_pow2 hs_q3 (s:=0) (k:=64) (by decide)
     change (getU64 (srcWord xs) 20489).toNat=(UInt64.ofNat ((v.quot .layer2).lo.val % 2 ^ 64)).toNat
     rw [hget 20489, show (20489 : Nat) = 20489 + 0 by decide, hsub, Nat.pow_zero, Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   | 4 =>
     apply uint64_ext
     have hsub:=subslice_pow2 hs_q4 (s:=0) (k:=64) (by decide)
     change (getU64 (srcWord xs) 20593).toNat=(UInt64.ofNat ((v.quot .layer3).lo.val % 2 ^ 64)).toNat
     rw [hget 20593, show (20593 : Nat) = 20593 + 0 by decide, hsub, Nat.pow_zero, Nat.div_one,
       uint64_ofNat_toNat (Nat.mod_lt _ h2p64_pos)]
   | _ + 5=>omega
 ·
   funext k
   rcases k with ⟨k,hk⟩
   match k with
   | 0 =>
     have hsub:=subslice_pow2 hs_q0 (s:=64) (k:=20) (by decide)
     have hlo_lt : (v.quot .top).lo.val / 2 ^ 64 < 2 ^ 20 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact (v.quot .top).lo.isLt)
     have hhi_lt : (v.quot .top).hi.val < 256:=Nat.lt_trans (v.quot .top).hi.isLt (by decide)
     have hmask : (getU64 (srcWord xs) 20261 &&& mask64 20).toNat=(v.quot .top).lo.val / 2 ^ 64:=by
       rw [hget_mask 20261 20 (by decide), show (20261 : Nat) = 20197 + 64 by decide,
         hsub,Nat.mod_eq_of_lt hlo_lt]
     change ((getU64 (srcWord xs) 20261 &&& mask64 20) |||
         (UInt64.ofNat (trailerFold v / 8 / 8 / 9 / 12 / 28 % 200) <<< UInt64.ofNat 20)) =
       UInt64.ofNat ((v.quot .top).lo.val / 2 ^ 64 + (v.quot .top).hi.val * 2 ^ 20)
     rw [hpeel.2.2.2.2.2.1]
     exact quot_hi_u64_eq _ 20 _ _ (by decide) hlo_lt hhi_lt hmask
   | 1 =>
     have hsub:=subslice_pow2 hs_q1 (s:=64) (k:=40) (by decide)
     have hlo_lt : (v.quot .layer0).lo.val / 2 ^ 64 < 2 ^ 40 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact (v.quot .layer0).lo.isLt)
     have hhi_lt : (v.quot .layer0).hi.val < 256:=Nat.lt_trans (v.quot .layer0).hi.isLt (by decide)
     have hmask : (getU64 (srcWord xs) 20345 &&& mask64 40).toNat=(v.quot .layer0).lo.val / 2 ^ 64:=by
       rw [hget_mask 20345 40 (by decide), show (20345 : Nat) = 20281 + 64 by decide,
         hsub,Nat.mod_eq_of_lt hlo_lt]
     change ((getU64 (srcWord xs) 20345 &&& mask64 40) |||
         (UInt64.ofNat (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 % 192) <<< UInt64.ofNat 40)) =
       UInt64.ofNat ((v.quot .layer0).lo.val / 2 ^ 64 + (v.quot .layer0).hi.val * 2 ^ 40)
     rw [hpeel.2.2.2.2.2.2.1]
     exact quot_hi_u64_eq _ 40 _ _ (by decide) hlo_lt hhi_lt hmask
   | 2 =>
     have hsub:=subslice_pow2 hs_q2 (s:=64) (k:=40) (by decide)
     have hlo_lt : (v.quot .layer1).lo.val / 2 ^ 64 < 2 ^ 40 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact (v.quot .layer1).lo.isLt)
     have hhi_lt : (v.quot .layer1).hi.val < 256:=Nat.lt_trans (v.quot .layer1).hi.isLt (by decide)
     have hmask : (getU64 (srcWord xs) 20449 &&& mask64 40).toNat=(v.quot .layer1).lo.val / 2 ^ 64:=by
       rw [hget_mask 20449 40 (by decide), show (20449 : Nat) = 20385 + 64 by decide,
         hsub,Nat.mod_eq_of_lt hlo_lt]
     change ((getU64 (srcWord xs) 20449 &&& mask64 40) |||
         (UInt64.ofNat (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192 % 165) <<< UInt64.ofNat 40)) =
       UInt64.ofNat ((v.quot .layer1).lo.val / 2 ^ 64 + (v.quot .layer1).hi.val * 2 ^ 40)
     rw [hpeel.2.2.2.2.2.2.2.1]
     exact quot_hi_u64_eq _ 40 _ _ (by decide) hlo_lt hhi_lt hmask
   | 3 =>
     have hsub:=subslice_pow2 hs_q3 (s:=64) (k:=40) (by decide)
     have hlo_lt : (v.quot .layer2).lo.val / 2 ^ 64 < 2 ^ 40 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact (v.quot .layer2).lo.isLt)
     have hhi_lt : (v.quot .layer2).hi.val < 256:=Nat.lt_trans (v.quot .layer2).hi.isLt (by decide)
     have hmask : (getU64 (srcWord xs) 20553 &&& mask64 40).toNat=(v.quot .layer2).lo.val / 2 ^ 64:=by
       rw [hget_mask 20553 40 (by decide), show (20553 : Nat) = 20489 + 64 by decide,
         hsub,Nat.mod_eq_of_lt hlo_lt]
     change ((getU64 (srcWord xs) 20553 &&& mask64 40) |||
         (UInt64.ofNat (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192 / 165 % 192) <<< UInt64.ofNat 40)) =
       UInt64.ofNat ((v.quot .layer2).lo.val / 2 ^ 64 + (v.quot .layer2).hi.val * 2 ^ 40)
     rw [hpeel.2.2.2.2.2.2.2.2.1]
     exact quot_hi_u64_eq _ 40 _ _ (by decide) hlo_lt hhi_lt hmask
   | 4 =>
     have hsub:=subslice_pow2 hs_q4 (s:=64) (k:=40) (by decide)
     have hlo_lt : (v.quot .layer3).lo.val / 2 ^ 64 < 2 ^ 40 :=
       Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact (v.quot .layer3).lo.isLt)
     have hhi_lt : (v.quot .layer3).hi.val < 256:=Nat.lt_trans (v.quot .layer3).hi.isLt (by decide)
     have hmask : (getU64 (srcWord xs) 20657 &&& mask64 40).toNat=(v.quot .layer3).lo.val / 2 ^ 64:=by
       rw [hget_mask 20657 40 (by decide), show (20657 : Nat) = 20593 + 64 by decide,
         hsub,Nat.mod_eq_of_lt hlo_lt]
     change ((getU64 (srcWord xs) 20657 &&& mask64 40) |||
         (UInt64.ofNat (trailerFold v / 8 / 8 / 9 / 12 / 28 / 200 / 192 / 165 / 192) <<< UInt64.ofNat 40)) =
       UInt64.ofNat ((v.quot .layer3).lo.val / 2 ^ 64 + (v.quot .layer3).hi.val * 2 ^ 40)
     rw [hpeel.2.2.2.2.2.2.2.2.2]
     exact quot_hi_u64_eq _ 40 _ _ (by decide) hlo_lt hhi_lt hmask
   | _ + 5=>omega
theorem decodeC_encodeBytes (v : CodecValue) :
  decodeC (encodeBytes v)=some (toWireABI v):=by
 have hlen : (encodeBytes v).length=2747:=length_encodeBytes v
 have hlit : little (encodeBytes v)=expectedRank v:=encodeBytes_little v
 obtain ⟨hv2,hv01,_,hdigs⟩:=runPasses_final_trailer (encodeBytes v) hlen
 have hstage42 : stage (load (encodeBytes v)) 42=trailerFold v:=by
  rw [stage_formula (load (encodeBytes v)) 42]
  change (load (encodeBytes v)).toNat / (2 ^ 20697 * groupRadix ^ 42)=trailerFold v
  rw [load_value _ hlen,hlit,
   show groupRadix ^ 42=156 ^ 168 by rw [factors.2.2.1,← Nat.pow_mul]]
  exact (expectedRank_fields v).2.2.2.2.2.2.2.2.2.2
 rw [hstage42] at hv01
 unfold decodeC
 rw [if_neg (fun h=>h hlen)]
 exact decodeFromPasses_of_little v (encodeBytes v) _ _ hlit hv2 hv01
  (fun k hk=>by rw [hdigs k hk,hlit])
theorem decodeC_eq_map_decodeBytes (xs : List UInt8) :
  decodeC xs=(decodeBytes xs).map toWireABI:=by
 cases h : decodeBytes xs with
 | none =>
  simp [(decodeC_none_iff xs).mpr h]
 | some v =>
  have heq : encodeBytes v=xs:=encode_decode_bytes h
  rw [← heq,decodeC_encodeBytes]
  rfl
end A156.CodecMachine
end
section
noncomputable section
namespace A156.P2.Wire
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.P2 A156.Frozen
open scoped Classical
attribute [local irreducible] topRows topMatch search
private theorem coreJob_pure_reads {A : Type} {P : Query→ Prop} (x : A) :
    Reads P (pure x : CoreJob A).run:=read_done x
private theorem coreJob_bind_reads {A B : Type} {P : Query→ Prop}
    {p : CoreJob A} {k : A→ CoreJob B}
    (hp : Reads P p.run) (hk : ∀ a,Reads P (k a).run) :
    Reads P (p >>= k).run:=read_link hp hk
theorem coreJob_pure_blocks {A : Type} (x : A) (h : World) :
    blocks (play h (pure x : CoreJob A).run).1=0:=by
  simp [Pure.pure,play,blocks]
theorem coreJob_bind_blocks {A B : Type} (p : CoreJob A) (k : A→ CoreJob B) (h : World) :
    blocks (play h (p >>= k).run).1 =
      blocks (play h p.run).1 + blocks (play h (k (eval h p)).run).1:=by
  change blocks (play h (link p.run fun v=>(k v).run)).1=_
  rw [link_blocks]
  rfl
theorem coreJob_call_blocks (q : Query) (safe : Core q) (h : World) :
  blocks (play h (call q safe).run).1=q.1 + 1:=by
 simp [call,query,play,blocks]
theorem coreJob_hash_blocks (bits kind l t i j step : Nat) (ns : List Node) (h : World) :
  blocks (play h (Frozen.hash bits kind l t i j step ns).run).1=(if kind=2 then 2 else 1):=by
 unfold Frozen.hash
 rw [coreJob_bind_blocks,coreJob_call_blocks,coreJob_pure_blocks,Nat.add_zero,circuit_length]
 split <;> rfl
theorem series_blocks_sum {A : Type} (f : Nat→ Job A) (n i : Nat) (h : World) :
    blocks (play h (series f n i)).1 =
      ((List.range' i n).map fun j => blocks (play h (f j)).1).sum := by
  induction n generalizing i with
  | zero=>simp [series,play,blocks]
  | succ n ih =>
    rw [series,link_blocks,link_blocks,List.range'_succ,List.map_cons,List.sum_cons]
    have hdone : blocks (play h (.done ((play h (f i)).2 :: (play h (series f n (i + 1))).2))).1=0:=by
      simp [play,blocks]
    rw [hdone,Nat.add_zero,ih (i + 1)]
theorem many_blocks_sum {A : Type} (f : Nat→ CoreJob A) (n i : Nat) (h : World) :
    blocks (play h (many f n i).run).1 =
      ((List.range' i n).map fun j => blocks (play h (f j).run).1).sum :=
  series_blocks_sum (fun j=>(f j).run) n i h
theorem many_blocks_const {A : Type} (f : Nat→ CoreJob A) (n i c : Nat) (h : World)
    (hf : ∀ j,i ≤ j→ j < i + n→ blocks (play h (f j).run).1=c) :
    blocks (play h (many f n i).run).1=n * c:=by
  rw [many_blocks_sum]
  induction n generalizing i with
  | zero=>simp
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.sum_cons,
      hf i (Nat.le_refl i) (by omega),
      ih (i + 1) (fun j h1 h2=>hf j (by omega) (by omega))]
    rw [Nat.succ_mul,Nat.add_comm]
theorem walk_blocks (step : Nat→ Node→ CoreJob Node)
  (hstep : ∀ i x h,blocks (play h (step i x).run).1=1)
  (n i : Nat) (v : Node) (h : World) :
  blocks (play h (walk step n i v).run).1=n:=by
 induction n generalizing i v with
 | zero=>exact coreJob_pure_blocks _ h
 | succ n ih =>
  unfold walk
  rw [coreJob_bind_blocks,hstep,coreJob_bind_blocks,ih,coreJob_pure_blocks,Nat.add_zero]
  omega
theorem frozen_coeffs_blocks (seed : Key) (l : Layer) (t g : Nat) (h : World) :
  blocks (play h (coeffs seed l t g).run).1=5:=by
 unfold coeffs
 rw [coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
 exact many_blocks_const _ 5 0 1 h fun _ _ _=>coreJob_call_blocks ..
private theorem lengthAt_ge_7 : ∀ l : Layer,7 ≤ lengthAt l:=by decide
theorem frozen_fullLeaf_blocks (l : Layer) (t lf v : Nat) (h : World) :
  blocks (play h (fullLeaf l t lf v).run).1=lengthAt l * (alphabet l - 1) + 2:=by
 unfold fullLeaf
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
 have h1 : blocks (play h (many (fun j=>walk (fun i x=>hash 121 0 l.val t lf j i [x])
   (alphabet l - 1) 0 (start v lf j)) (lengthAt l - 7) 0).run).1 =
   (lengthAt l - 7) * (alphabet l - 1) :=
  many_blocks_const _ _ _ _ h fun _ _ _ =>
   walk_blocks _ (fun _ _ _=>coreJob_hash_blocks ..) _ _ _ h
 have h2 : blocks (play h (many (fun j=>walk (fun i x =>
   let m:=2 * ((alphabet l - 1 - 1 - i) % ((lengthAt l - 7 + 1) / 2))
   hash 121 1 l.val t lf j i [x,
    ((eval h (many (fun j=>walk (fun i x=>hash 121 0 l.val t lf j i [x])
     (alphabet l - 1) 0 (start v lf j)) (lengthAt l - 7) 0)).map History.finish).getD m 0,
    ((eval h (many (fun j=>walk (fun i x=>hash 121 0 l.val t lf j i [x])
     (alphabet l - 1) 0 (start v lf j)) (lengthAt l - 7) 0)).map History.finish).getD (m + 1) 0])
   (alphabet l - 1) 0 (start v lf j)) 7 (lengthAt l - 7)).run).1 =
   7 * (alphabet l - 1) :=
  many_blocks_const _ _ _ _ h fun _ _ _ =>
   walk_blocks _ (fun _ _ _=>coreJob_hash_blocks ..) _ _ _ h
 rw [h1,h2,coreJob_hash_blocks]
 have hlen : 7 ≤ lengthAt l:=lengthAt_ge_7 l
 rw [if_pos rfl,Nat.add_zero,← Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel hlen]
theorem frozen_sibling_blocks (seed : Key) (l : Layer) (t lf : Nat) (h : World) :
  blocks (play h (sibling seed l t lf).run).1=lengthAt l * (alphabet l - 1) + 7:=by
 unfold sibling
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero,
  frozen_coeffs_blocks,frozen_fullLeaf_blocks]
 omega
theorem frozen_prepare_blocks (render : Renderer) (k : Key) (top : Top) (d : Draw)
  (l : Fin 3) (x : Material) (h : World) :
  blocks (play h ((Frozen.signer render).prepare k top d ⟨l.val,by omega⟩ x)).1=a156SibC l:=by
 change blocks (play h (Frozen.prepare k d.pos ⟨l.val,by omega⟩ x).run).1=_
 unfold Frozen.prepare
 rw [coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero,frozen_sibling_blocks]
 rcases l with ⟨l,hl⟩
 match l with
 | 0=>change 21 * (55 - 1) + 7=1141; decide
 | 1=>change 22 * (44 - 1) + 7=953; decide
 | 2=>change 21 * (55 - 1) + 7=1141; decide
 | _ + 3=>omega
theorem frozen_upper_blocks (seed : Key) (lf : Nat) (h : World) :
  blocks (play h (Frozen.upper seed lf).run).1=a156OpC:=by
 unfold Frozen.upper
 rw [coreJob_bind_blocks,frozen_coeffs_blocks,frozen_fullLeaf_blocks]
 decide
theorem frozen_finish_blocks (render : Renderer) (k : Key) (top : Top) (r : Salt)
  (d : Draw) (x : Material) (h : World) :
  blocks (play h ((Frozen.signer render).finish k top r d x)).1=a156OpC:=by
 change blocks (play h (Frozen.finish render k top r d x).run).1=_
 unfold Frozen.finish
 rw [coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero,frozen_upper_blocks]
private theorem sum_range_ite_eq (n k c d : Nat) (hk : k < n) :
   ((List.range' 0 n).map fun g => if k = g then c else d).sum = c + (n - 1) * d := by
 have hgen : ∀ m i,i ≤ k→ k < i + m→
     ((List.range' i m).map fun g => if k = g then c else d).sum = c + (m - 1) * d := by
   intro m
   induction m with
   | zero=>intro i _ h2; omega
   | succ m ih =>
     intro i h1 h2
     rw [List.range'_succ,List.map_cons,List.sum_cons]
     by_cases he : k=i
     · rw [if_pos he]
       have hrest : ((List.range' (i + 1) m).map fun g => if k = g then c else d).sum = m * d := by
         clear ih h1 h2
         have hconst : ∀ s n,i + 1 ≤ s→
             ((List.range' s n).map fun g => if k = g then c else d).sum = n * d := by
           intro s n
           induction n generalizing s with
           | zero=>intro _; simp
           | succ n ihn =>
             intro hs
             rw [List.range'_succ, List.map_cons, List.sum_cons, if_neg (by omega),
               ihn (s + 1) (by omega),Nat.succ_mul,Nat.add_comm]
         exact hconst (i + 1) m (Nat.le_refl _)
       rw [hrest,Nat.add_sub_cancel]
     · rw [if_neg he, ih (i + 1) (by omega) (by omega)]
       cases m with
       | zero=>omega
       | succ m =>
         simp only [Nat.add_sub_cancel,Nat.succ_mul]
         omega
 exact hgen n 0 (Nat.zero_le k) (by omega)
theorem frozen_group_blocks (seed : Key) (l : Layer) (t g : Nat) (pre : Pre) (h : World) :
   blocks (play h (Frozen.group seed l t g pre).run).1 =
     if pre.lf / 4=g then 3 * (lengthAt l * (alphabet l - 1) + 2)
     else 5 + 4 * (lengthAt l * (alphabet l - 1) + 2):=by
 let leafC:=lengthAt l * (alphabet l - 1) + 2
 unfold Frozen.group
 rw [coreJob_bind_blocks]
 by_cases hg : pre.lf / 4=g
 · rw [if_pos hg,if_pos hg,coreJob_pure_blocks,Nat.zero_add,many_blocks_sum]
   have hrem : pre.lf % 4 < 4:=Nat.mod_lt _ (by decide)
   have hcongr : ∀ j ∈ List.range' 0 4,
       blocks (play h (if pre.lf=4 * g + j then pure ⟨pre.node,[]⟩ else
         fullLeaf l t (4 * g + j) (eval h (pure pre.coeff))).run).1 =
       if pre.lf % 4=j then 0 else leafC:=fun j hj=>by
     have hj4 : j < 4:=by simpa using (List.mem_range'_1.mp hj).2
     by_cases he : pre.lf % 4=j
     · have hlf : pre.lf = 4 * g + j := by omega
       rw [if_pos hlf,if_pos he,coreJob_pure_blocks]
     · have hlf : pre.lf ≠ 4 * g + j := by omega
       rw [if_neg hlf,if_neg he]
       exact frozen_fullLeaf_blocks l t (4 * g + j) _ h
   rw [List.map_congr_left hcongr,sum_range_ite_eq 4 (pre.lf % 4) 0 leafC hrem]
   simp [leafC]
 · rw [if_neg hg,if_neg hg,frozen_coeffs_blocks]
   have hm:=many_blocks_const (fun j =>
     if pre.lf=4 * g + j then pure ⟨pre.node,[]⟩ else
       fullLeaf l t (4 * g + j) (eval h (coeffs seed l t g))) 4 0 leafC h fun j _ hj4=>by
     have hne : pre.lf ≠ 4 * g + j:=by omega
     rw [if_neg hne]
     exact frozen_fullLeaf_blocks l t (4 * g + j) _ h
   rw [hm]
theorem frozen_rows_blocks (seed : Key) (v : Fin 3) (t : Nat) (pre : Pre)
  (hpre : pre.lf < Frozen.N v.val) (h : World) :
  blocks (play h (Frozen.rows seed ⟨v.val,by omega⟩ t pre).run).1=a156LvsC v:=by
 let lv : Layer:=⟨v.val,by omega⟩
 let leafC:=lengthAt lv * (alphabet lv - 1) + 2
 unfold Frozen.rows
 rw [coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero,many_blocks_sum]
 have hcongr : ∀ g ∈ List.range' 0 (Frozen.N lv.val / 4),
   blocks (play h (Frozen.group seed lv t g pre).run).1 =
    if pre.lf / 4=g then 3 * leafC else 5 + 4 * leafC :=
  fun g _=>frozen_group_blocks seed lv t g pre h
 rw [List.map_congr_left hcongr]
 have hlt : pre.lf / 4 < Frozen.N lv.val / 4:=by
  have hcomp:=complete_groups lv
  change pre.lf < Frozen.N lv.val at hpre
  omega
 rw [sum_range_ite_eq (Frozen.N lv.val / 4) (pre.lf / 4) (3 * leafC) (5 + 4 * leafC) hlt]
 dsimp only [lv,leafC]
 rcases v with ⟨v,hv⟩
 match v with
 | 0=>change 3 * (21 * 54 + 2) + (512 / 4 - 1) * (5 + 4 * (21 * 54 + 2))=581131; decide
 | 1=>change 3 * (22 * 43 + 2) + (992 / 4 - 1) * (5 + 4 * (22 * 43 + 2))=940703; decide
 | 2=>change 3 * (21 * 54 + 2) + (512 / 4 - 1) * (5 + 4 * (21 * 54 + 2))=581131; decide
 | _ + 3=>omega
theorem frozen_privateChain_blocks (seed : Key) (pos j a : Nat) (h : World) :
  blocks (play h (privateChain seed pos j a).run).1=6:=by
 unfold privateChain
 rw [coreJob_bind_blocks,coreJob_call_blocks,walk_blocks _ (fun _ _ _=>coreJob_hash_blocks ..)]
 rfl
theorem frozen_bottom_blocks (seed : Key) (pos j : Nat) (h : World) :
  blocks (play h (bottom seed pos j).run).1=13:=by
 unfold bottom
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,
  frozen_privateChain_blocks,frozen_privateChain_blocks,coreJob_hash_blocks]
 decide
theorem frozen_ringLevel_blocks (pos i : Nat) (xs : Nodes) (h : World) :
  blocks (play h (ringLevel pos i xs).run).1=2053 * 9:=by
 unfold ringLevel
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
 rw [many_blocks_const _ 2053 0 8 h fun _ _ _ =>
    walk_blocks _ (fun _ _ _=>coreJob_hash_blocks ..) _ _ _ h,
   many_blocks_const _ 2053 0 1 h fun _ _ _=>coreJob_hash_blocks ..]
theorem frozen_collect_blocks (level : Nat→ Nodes→ CoreJob (Nodes × Hist))
  (cost : Nat→ Nat) (hcost : ∀ i xs h,blocks (play h (level i xs).run).1=cost i)
  (n : Nat) (xs : Nodes) (h : World) :
  blocks (play h (collect level n xs).run).1=((List.range n).map cost).sum:=by
 induction n generalizing xs with
 | zero=>exact coreJob_pure_blocks _ h
 | succ n ih =>
  unfold collect
  rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero,
   hcost,ih,List.range_succ,List.map_append,List.map_singleton,List.sum_append,
   List.sum_singleton,Nat.add_comm]
theorem frozen_subLevel_blocks (pos o i : Nat) (xs : Nodes) (h : World) :
   blocks (play h (subLevel pos o i xs).run).1 =
     2 ^ (i + 1) * 11 + (if i=0 then 0 else 2 ^ i):=by
 unfold subLevel
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
 rw [many_blocks_const _ (2 ^ (i + 1)) 0 11 h fun _ _ _ =>
   walk_blocks _ (fun _ _ _=>coreJob_hash_blocks ..) _ _ _ h]
 by_cases hi : i=0
 · rw [if_pos hi,if_pos hi,coreJob_pure_blocks]
 · rw [if_neg hi,if_neg hi,
     many_blocks_const _ (2 ^ i) 0 1 h fun _ _ _=>coreJob_hash_blocks ..]
   simp only [Nat.mul_one,Nat.add_zero]
theorem frozen_forest_blocks (seed : Key) (p : Position) (h : World) :
  blocks (play h (Frozen.forest seed p).run).1 =
   2053 * (13 + 38 * 9) + owners p * (126 * 11 + 62):=by
 unfold Frozen.forest
 rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
 rw [many_blocks_const _ 2053 0 13 h fun _ _ _=>frozen_bottom_blocks ..,
   frozen_collect_blocks _ (fun _=>2053 * 9) (fun _ _ _=>frozen_ringLevel_blocks ..),
   many_blocks_const _ (owners p) 0 (126 * 11 + 62) h fun o _ _=>by
    rw [frozen_collect_blocks _ (fun i=>2 ^ (i + 1) * 11 + (if i=0 then 0 else 2 ^ i))
     (fun _ _ _=>frozen_subLevel_blocks ..)]
    decide]
 have hring : ((List.range 38).map fun _=>2053 * 9).sum=2053 * (38 * 9):=by decide
 rw [hring]
 omega
theorem owners_eq_of_shClass (p : Position) :
   owners p=match (shClass p).val with | 0=>16 | 1=>32 | _=>64:=by
 unfold owners arity shClass
 have h1:=p.f1.isLt
 have h3:=p.f3.isLt
 by_cases c1 : p.f1.val < 960 <;> by_cases c3 : p.f3.val < 312
 · simp [c1,c3]
 · simp [c1,c3]
 · simp [c1,c3]
 · simp [c1,c3]
theorem frozen_forest_blocks_le_rdC (seed : Key) (p : Position) (h : World) :
  blocks (play h (Frozen.forest seed p).run).1 ≤ a156RdC (shClass p):=by
 rw [frozen_forest_blocks,owners_eq_of_shClass]
 rcases hcls : shClass p with ⟨c,hc⟩
 match c with
 | 0 | 1 | 2=>dsimp only [a156RdC]; decide
 | _ + 3=>omega
theorem frozen_hard_shapes :
  Tr.hard (htShape 0)=115476 ∧
  Tr.hard (htShape 1)=149200 ∧
  Tr.hard (htShape 2)=118272 ∧
  Tr.hard (htShape 3)=101364 ∧
  Tr.hard (ownerShape 4)=55480 ∧
  Tr.hard (ownerShape 5)=60280 ∧
  Tr.hard (ownerShape 6)=65720:=by
 decide
private theorem reads_many {A : Type} {P : Query→ Prop} (f : Nat→ CoreJob A) (n i : Nat)
    (hf : ∀ j,Reads P (f j).run) : Reads P (many f n i).run :=
  read_series (fun j=>(f j).run) n i hf
private theorem reads_walk {P : Query→ Prop} (step : Nat→ Node→ CoreJob Node)
    (hstep : ∀ i x,Reads P (step i x).run) (n i : Nat) (v : Node) :
    Reads P (walk step n i v).run:=by
  induction n generalizing i v with
  | zero=>exact coreJob_pure_reads _
  | succ n ih =>
    unfold walk
    exact coreJob_bind_reads (hstep i v) fun w=>coreJob_bind_reads (ih (i + 1) w) fun _=>coreJob_pure_reads _
private theorem reads_collect {P : Query→ Prop}
    (level : Nat→ Nodes→ CoreJob (Nodes × Hist))
    (hl : ∀ i xs,Reads P (level i xs).run) (n : Nat) (xs : Nodes) :
    Reads P (collect level n xs).run:=by
  induction n generalizing xs with
  | zero=>exact coreJob_pure_reads _
  | succ n ih =>
    unfold collect
    exact coreJob_bind_reads (hl n xs) fun z=>coreJob_bind_reads (ih z.1) fun _=>coreJob_pure_reads _
private theorem reads_forL {A B : Type} {P : Query→ Prop} (f : A→ CoreJob B)
    (hf : ∀ a,Reads P (f a).run) (xs : List A) : Reads P (forL f xs).run:=by
  induction xs with
  | nil=>exact coreJob_pure_reads _
  | cons a xs ih =>
    unfold forL
    exact coreJob_bind_reads (hf a) fun _=>coreJob_bind_reads ih fun _=>coreJob_pure_reads _
private theorem reads_hash {P : Query→ Prop} (bits kind l t i j step : Nat) (ns : List Node)
    (hq : P (circuit kind l t i j step ns)) :
    Reads P (Frozen.hash bits kind l t i j step ns).run :=
  coreJob_bind_reads (read_ask _ _ hq fun _=>read_done _) fun _=>coreJob_pure_reads _
theorem frozen_coeffs_reads (sk : Secret) (msg : Message) (seed : Key) (l : Layer) (t g : Nat) :
  Reads (flowQueryLayout sk msg).isPlain (coeffs seed l t g).run :=
 coreJob_bind_reads (reads_many _ 5 0 fun j =>
  read_ask _ _ (groupKey_isPlain sk msg seed l.val t g j) fun _=>read_done _) fun _=>coreJob_pure_reads _
theorem frozen_fullLeaf_reads (sk : Secret) (msg : Message) (l : Layer) (t lf v : Nat) :
   Reads (flowQueryLayout sk msg).isPlain (fullLeaf l t lf v).run:=by
 unfold fullLeaf
 refine coreJob_bind_reads (reads_many _ _ _ fun _=>reads_walk _ (fun _ _ =>
   reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inl (by decide)) ..)) _ _ _) fun _ =>
   coreJob_bind_reads (reads_many _ _ _ fun _=>reads_walk _ (fun _ _ =>
     reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inl (by decide)) ..)) _ _ _) fun _ =>
     coreJob_bind_reads (reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inl (by decide)) ..))
       fun _=>coreJob_pure_reads _
theorem frozen_sibling_reads (sk : Secret) (msg : Message) (seed : Key) (l : Layer) (t lf : Nat) :
  Reads (flowQueryLayout sk msg).isPlain (sibling seed l t lf).run :=
 coreJob_bind_reads (frozen_coeffs_reads sk msg seed l t (lf / 4)) fun _ =>
  coreJob_bind_reads (frozen_fullLeaf_reads sk msg l t (lf ^^^ 1) _) fun _=>coreJob_pure_reads _
theorem frozen_prepare_reads (render : Renderer) (sk : Secret) (msg : Message)
  (top : Top) (d : Draw) (l : Fin 3) (x : Material) :
  Reads (flowQueryLayout sk msg).isPlain
   ((Frozen.signer render).prepare (seedOf sk) top d ⟨l.val,by omega⟩ x) :=
 coreJob_bind_reads (frozen_sibling_reads sk msg (seedOf sk) ⟨l.val,by omega⟩ _ _) fun _=>coreJob_pure_reads _
theorem frozen_rows_reads (sk : Secret) (msg : Message) (seed : Key) (l : Layer) (t : Nat)
   (pre : Pre) : Reads (flowQueryLayout sk msg).isPlain (Frozen.rows seed l t pre).run:=by
 unfold Frozen.rows
 refine coreJob_bind_reads (reads_many _ _ _ fun g => ?_) fun _=>coreJob_pure_reads _
 unfold Frozen.group
 refine coreJob_bind_reads ?_ fun coeff=>reads_many _ 4 0 fun j => ?_
 · split
   · exact coreJob_pure_reads _
   · exact frozen_coeffs_reads sk msg seed l t g
 · split
   · exact coreJob_pure_reads _
   · exact frozen_fullLeaf_reads sk msg l t (4 * g + j) coeff
theorem frozen_upper_reads (sk : Secret) (msg : Message) (seed : Key) (lf : Nat) :
  Reads (flowQueryLayout sk msg).isPlain (Frozen.upper seed lf).run :=
 coreJob_bind_reads (frozen_coeffs_reads sk msg seed 3 0 (lf / 4)) fun _ =>
  frozen_fullLeaf_reads sk msg 3 0 lf _
theorem frozen_finish_reads (render : Renderer) (sk : Secret) (msg : Message)
  (top : Top) (r : Salt) (d : Draw) (x : Material) :
  Reads (flowQueryLayout sk msg).isPlain
   ((Frozen.signer render).finish (seedOf sk) top r d x) :=
 coreJob_bind_reads (frozen_upper_reads sk msg (seedOf sk) d.pos.f3.val) fun _=>coreJob_pure_reads _
theorem terminalPRF_isPlain (sk : Secret) (msg : Message) (key : Key) (pos idx comp : Nat) :
  (flowQueryLayout sk msg).isPlain (terminalPRF key pos idx comp):=by
 refine tag_one_isPlain sk msg ?_
 rw [terminalPRF,one_tag]
 unfold hdr
 omega
theorem frozen_forest_reads (sk : Secret) (msg : Message) (seed : Key) (p : Position) :
   Reads (flowQueryLayout sk msg).isPlain (Frozen.forest seed p).run:=by
 unfold Frozen.forest
 refine coreJob_bind_reads (reads_many _ 2053 0 fun j => ?_) fun ts =>
   coreJob_bind_reads (reads_collect _ (fun i xs => ?_) 38 _) fun rs =>
     coreJob_bind_reads (reads_many _ _ 0 fun o=>reads_collect _ (fun i xs => ?_) 6 _) fun _=>coreJob_pure_reads _
 · unfold bottom
   have hpc : ∀ a,Reads (flowQueryLayout sk msg).isPlain (privateChain seed (positionWord p) j a).run:=fun a =>
     coreJob_bind_reads (read_ask _ _ (terminalPRF_isPlain sk msg seed (positionWord p) j a) fun _=>read_done _) fun _ =>
       reads_walk _ (fun _ _ =>
         reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) ..)) _ _ _
   exact coreJob_bind_reads (hpc 1) fun _=>coreJob_bind_reads (hpc 2) fun _ =>
     coreJob_bind_reads (reads_hash _ _ _ _ _ _ _ _
       (circuit_plain_kind sk msg (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) ..)) fun _=>coreJob_pure_reads _
 · unfold ringLevel
   exact coreJob_bind_reads (reads_many _ 2053 0 fun _=>reads_walk _ (fun _ _ =>
       reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inr (.inr (.inr (.inl rfl)))) ..)) _ _ _) fun _ =>
     coreJob_bind_reads (reads_many _ 2053 0 fun _ =>
       reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inr (.inr (.inr (.inr (.inl rfl))))) ..))
       fun _=>coreJob_pure_reads _
 · unfold subLevel
   refine coreJob_bind_reads (reads_many _ _ 0 fun _=>reads_walk _ (fun _ _ =>
       reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inr (.inl rfl)) ..)) _ _ _) fun _ =>
     coreJob_bind_reads ?_ fun _=>coreJob_pure_reads _
   split
   · exact coreJob_pure_reads _
   · exact reads_many _ _ 0 fun _ =>
       reads_hash _ _ _ _ _ _ _ _ (circuit_plain_kind sk msg (.inr (.inr (.inl rfl))) ..)
private theorem fillM_reads {P : Query→ Prop} (b : Nat)
    (nl nr : St→ CoreJob (Option VT × St))
    (hnl : ∀ s,Reads P (nl s).run) (hnr : ∀ s,Reads P (nr s).run)
    (fuel : Nat) (hf : Half) : Reads P (fillM b nl nr fuel hf).run:=by
  induction fuel generalizing hf with
  | zero=>exact coreJob_pure_reads _
  | succ fuel ih =>
    unfold fillM
    split
    · exact coreJob_pure_reads _
    · split
      · exact coreJob_bind_reads (hnl hf.l) fun res=>by
          rcases res with ⟨x,l'⟩
          cases x with
          | none=>exact coreJob_pure_reads _
          | some _=>exact ih _
      · exact coreJob_bind_reads (hnr hf.r) fun res=>by
          rcases res with ⟨y,r'⟩
          cases y with
          | none=>exact coreJob_pure_reads _
          | some _=>exact ih _
private theorem nextM_reads {P : Query→ Prop} (c : Ctx)
    (hc : ∀ k i n x y,Reads P (c.ask k i n x y).run) :
    ∀ tr k i s,Reads P (nextM c tr k i s).run
  | .tip r,k,i,.tip seen=>by
    unfold nextM
    split
    · exact coreJob_bind_reads (hc k i seen.length _ _) fun _=>coreJob_pure_reads _
    · exact coreJob_pure_reads _
  | .join b n tl tr,k,i,.join seen l r xs ys q=>by
    unfold nextM
    split
    · refine coreJob_bind_reads (fillM_reads b _ _ (nextM_reads c hc tl (k - 1) (2 * i))
        (nextM_reads c hc tr (k - 1) (2 * i + 1)) _ _) fun res => ?_
      rcases res with ⟨ok,hf⟩
      dsimp only
      cases ok with
      | false=>exact coreJob_pure_reads _
      | true =>
        cases hf.q with
        | nil=>dsimp only; exact coreJob_pure_reads _
        | cons p q' => dsimp only; exact coreJob_bind_reads (hc k i 0 p.1.val p.2.val) fun _ => coreJob_pure_reads _
    · exact coreJob_pure_reads _
  | .tip _,_,_,.join .. => coreJob_pure_reads _
  | .join ..,_,_,.tip _=>coreJob_pure_reads _
private theorem addM_reads {P : Query→ Prop} (c : Ctx)
    (hc : ∀ k i n x y,Reads P (c.ask k i n x y).run) (k i : Nat)
    (ps : List (Node × Node)) (m : List ((Node × Node) × Node)) :
    Reads P (addM c k i ps m).run:=by
  induction ps generalizing m with
  | nil=>exact coreJob_pure_reads _
  | cons p ps ih =>
    unfold addM
    split
    · exact ih m
    · exact coreJob_bind_reads (hc k i 0 p.1 p.2) fun _=>ih _
private theorem batchM_reads {P : Query→ Prop} (c : Ctx)
    (hc : ∀ k i n x y,Reads P (c.ask k i n x y).run) :
    ∀ tr k i s,Reads P (batchM c tr k i s).run
  | .tip r,k,i,.tip seen=>by
    unfold batchM
    exact coreJob_bind_reads (reads_forL _ (fun n=>hc k i n _ _) _) fun _=>coreJob_pure_reads _
  | .join b n tl tr,k,i,.join seen l r _ _ _=>by
    unfold batchM
    exact coreJob_bind_reads (batchM_reads c hc tl (k - 1) (2 * i) l) fun _ =>
      coreJob_bind_reads (batchM_reads c hc tr (k - 1) (2 * i + 1) r) fun _ =>
        coreJob_bind_reads (addM_reads c hc k i _ seen) fun _=>coreJob_pure_reads _
  | .tip _,_,_,.join .. => coreJob_pure_reads _
  | .join ..,_,_,.tip _=>coreJob_pure_reads _
theorem searchM_reads {P : Query→ Prop} (c : Ctx)
    (hc : ∀ k i n x y,Reads P (c.ask k i n x y).run) (tr : Tr) (k : Nat) :
    Reads P (searchM c tr k).run:=by
  cases tr with
  | tip _=>exact coreJob_pure_reads _
  | join b n tl tr =>
    unfold searchM
    refine coreJob_bind_reads (fillM_reads b _ _ (nextM_reads c hc tl (k - 1) 0)
      (nextM_reads c hc tr (k - 1) 1) _ _) fun res => ?_
    rcases res with ⟨_,hf⟩
    dsimp only
    cases hf.q with
    | cons _ _=>dsimp only; exact coreJob_pure_reads _
    | nil =>
      dsimp only
      exact coreJob_bind_reads (batchM_reads c hc tl (k - 1) 0 hf.l) fun _ =>
        coreJob_bind_reads (batchM_reads c hc tr (k - 1) 1 hf.r) fun _=>coreJob_pure_reads _
def CursorReads (P : Query→ Prop) : Cursor→ Prop
 | .batch _=>True
 | .lazy c _ _ _ _ _ _ => ∀ k i n x y,Reads P (c.ask k i n x y).run
theorem advance_reads {P : Query→ Prop} (cur : Cursor) (hc : CursorReads P cur) :
    Reads P (advance cur).run:=by
  cases cur with
  | batch ps=>exact coreJob_pure_reads _
  | lazy c b n l r k h =>
    unfold advance
    refine coreJob_bind_reads (fillM_reads b _ _ (nextM_reads c hc l (k - 1) 0)
      (nextM_reads c hc r (k - 1) 1) _ _) fun res => ?_
    rcases res with ⟨_,hf⟩
    dsimp only
    cases hf.q with
    | cons _ _=>dsimp only; exact coreJob_pure_reads _
    | nil =>
      dsimp only
      split
      · exact coreJob_bind_reads (batchM_reads c hc l (k - 1) 0 hf.l) fun _ =>
          coreJob_bind_reads (batchM_reads c hc r (k - 1) 1 hf.r) fun _=>coreJob_pure_reads _
      · exact coreJob_pure_reads _
theorem advance_preserves_cursorReads {P : Query→ Prop} (cur : Cursor) (hc : CursorReads P cur)
    (h : World) (cur' : Cursor) (pk : Pick)
    (heq : eval h (advance cur) = some (cur', pk)) : CursorReads P cur' := by
  cases cur with
  | batch ps =>
    unfold advance at heq
    rw [eval_pure] at heq
    cases ps with
    | nil=>simp [fromList] at heq
    | cons p ps' =>
      simp only [fromList,Option.some.injEq,Prod.mk.injEq] at heq
      rw [← heq.1]; trivial
  | lazy c b n l r k hf =>
    unfold advance at heq
    rw [eval_bind] at heq
    cases hq : (eval h (fillM b (nextM c l (k - 1) 0) (nextM c r (k - 1) 1) (l.cap + r.cap) hf)).2.q with
    | cons p ps =>
      simp only [hq,eval_pure,Option.some.injEq,Prod.mk.injEq] at heq
      rw [← heq.1]; exact hc
    | nil =>
      simp only [hq] at heq
      split at heq
      · simp only [eval_bind,eval_pure] at heq
        cases hlist : ((pairs b _ _).filter _).take _ with
        | nil=>rw [hlist] at heq; simp [fromList] at heq
        | cons p ps =>
          rw [hlist] at heq
          simp only [fromList,Option.some.injEq,Prod.mk.injEq] at heq
          rw [← heq.1]; trivial
      · rw [eval_pure] at heq; contradiction
theorem treeCtx_lower_reads (sk : Secret) (msg : Message) (v : Fin 3) (p : Position)
   (rows : List Node) :
   ∀ k i n x y,Reads ((flowQueryLayout sk msg).isTQ v p)
     ((treeCtx v.val (treeAt p ⟨v.val,by omega⟩) rows).ask k i n x y).run :=
 fun k i n x y => reads_hash 120 3 v.val (treeAt p ⟨v.val, by omega⟩) i (k - 1) n [x, y]
   (circuit_tree_isTQ sk msg v p i (k - 1) n [x,y])
private theorem bg_mod40 (pos layer owner : Nat) (hp : pos < 2 ^ 40) :
  bg pos layer owner % 2 ^ 40=pos:=by
 unfold bg
 have h1 : pos % 2 ^ 40=pos:=Nat.mod_eq_of_lt hp
 rw [h1]
 have heq : pos + layer % 256 * 2 ^ 40 + owner % 2 ^ 16 * 2 ^ 48 =
   pos + (layer % 256 + owner % 2 ^ 16 * 2 ^ 8) * 2 ^ 40:=by omega
 rw [heq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hp]
theorem ownerCtx_reads (sk : Secret) (msg : Message) (p : Position) (tops : List Pair) :
   ∀ k i n x y,Reads ((flowQueryLayout sk msg).isFQ p)
     ((ownerCtx (positionWord p) tops).ask k i n x y).run:=by
 intro k i n x y
 dsimp only [ownerCtx]
 by_cases hk : k=0
 · rw [if_pos hk]
   exact reads_hash 120 9 0 (bg (positionWord p) 0 i) i 0 n [x,y]
     (circuit_owner_isFQ sk msg (.inl rfl) p 0 (bg (positionWord p) 0 i) i 0 n [x,y]
       (bg_mod40 (positionWord p) 0 i (positionWord_lt p)))
 · rw [if_neg hk]
   exact reads_hash 120 10 (k - 1) (bg (positionWord p) 0 0) i 0 0 [x,y]
     (circuit_owner_isFQ sk msg (.inr rfl) p (k - 1) (bg (positionWord p) 0 0) i 0 0 [x,y]
       (bg_mod40 (positionWord p) 0 0 (positionWord_lt p)))
theorem startCursor_reads {P : Query→ Prop} (ctx : Ctx)
    (hc : ∀ k i n x y,Reads P (ctx.ask k i n x y).run) (k : Nat) (tr : Tr) :
    CursorReads P (startCursor ctx k tr):=by
  cases tr with
  | tip _=>trivial
  | join _ _ _ _=>exact hc
theorem paused_search_reads {P : Query→ Prop} (sk : Secret) (msg : Message)
    (k : Key) (p : Position) (l : Layer) (nd : Node) :
    ∀ n j (x : Material) (b : Basis) (cur : Cursor),
      CursorReads P cur→
      Reads (fun q=>(flowQueryLayout sk msg).isCov l p q∨P q)
        (search (fun u=>(pull k p l u).run) p l nd n j {x with paused:=some (b,cur)})
  | 0,_,_,_,_,_=>by rw [search]; exact read_done _
  | n + 1,j,x,b,cur,hc=>by
    rw [search]
    have hpull_eq : (pull k p l {x with paused:=some (b,cur)}).run =
        link (advance cur).run fun found =>
          .done (found.map fun y=>(pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)):=rfl
    rw [hpull_eq,link_assoc]
    intro h q hmem
    rw [play_link,List.map_append,List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact .inr (advance_reads cur hc h q h1)
    · cases hres : (play h (advance cur).run).2 with
      | none =>
        rw [hres] at h2
        simp only [Option.map_none,link,play,List.map_nil,List.not_mem_nil] at h2
      | some y =>
        rcases y with ⟨cur',pk⟩
        rw [hres] at h2
        change q ∈ (play h (.ask (wotsKey p l (nodes pk)) fun z =>
          let verdict:=judge l nd z
          if verdict = .take then .done (some (pause {x with paused := some (b, cur)} b cur' pk, nodes pk))
          else match transition j verdict with
            | none => .done none
            | some k' => search (fun u => (pull k p l u).run) p l nd n k'
                (pause {x with paused := some (b, cur)} b cur' pk))).1.map Prod.fst at h2
        rw [play,List.map_cons,List.mem_cons] at h2
        rcases h2 with rfl | h3
        · exact .inl (wotsKey_isCov sk msg p l (nodes pk))
        · have hc' : CursorReads P cur' :=
            advance_preserves_cursorReads cur hc h cur' pk hres
          dsimp only at h3
          split at h3
          · simp [play] at h3
          · split at h3
            · simp [play] at h3
            · exact paused_search_reads sk msg k p l nd n _
                {x with paused := some (b, cur), pick := pk} b cur' hc' h q h3
def pausedFtsSearch (k : Key) (p : Position) (nd : Node) (f : Forest) (x : Material) :
  Job (Option (Material × Pair)) :=
 search (fun u=>(pull k p 0 u).run) p 0 nd (limit 0) 13
  {x with paused:=some (.fts f,ownerCursor p f)}
def pausedTreeSearch (k : Key) (p : Position) (v : Fin 3) (nd : Node) (rs : List Row) (x : Material) :
   Job (Option (Material × Pair)) :=
 search (fun u => (pull k p ⟨v.val + 1, by omega⟩ u).run) p ⟨v.val + 1, by omega⟩ nd
   (limit ⟨v.val + 1,by omega⟩) 13
   {x with paused:=some (.lower rs,treeCursor ⟨v.val,by omega⟩ (treeAt p ⟨v.val,by omega⟩) (rs.map Row.node))}
theorem frozen_fts_search_factor (k : Key) (p : Position) (nd : Node) (x : Material)
   (hx : x.paused=none) :
   search (fun u=>(pull k p 0 u).run) p 0 nd (limit 0) 13 x =
     link (Frozen.forest k p).run fun f=>pausedFtsSearch k p nd f x:=by
 have hlim : limit 0=704099 + 1:=rfl
 rw [hlim,search]
 have hpull : (pull k p 0 x).run =
     link (Frozen.forest k p).run fun f =>
       link (advance (ownerCursor p f)).run fun found =>
         .done (found.map fun y=>(pause x (.fts f) y.1 y.2,nodes y.2)):=by
   unfold pull launch
   rw [hx]
   simp only [↓reduceIte]
   change link (link (Frozen.forest k p).run fun f => .done (Basis.fts f,ownerCursor p f))
     (fun live=>link (advance live.2).run fun found =>
       .done (found.map fun y=>(pause x live.1 y.1 y.2,nodes y.2)))=_
   rw [link_assoc]
   rfl
 rw [hpull,link_assoc]
 congr 1; funext f
 unfold pausedFtsSearch
 rw [hlim,search]
 have hpull2 : (pull k p 0 {x with paused:=some (.fts f,ownerCursor p f)}).run =
     link (advance (ownerCursor p f)).run fun found =>
       .done (found.map fun y=>(pause x (.fts f) y.1 y.2,nodes y.2)):=rfl
 rw [hpull2]
theorem frozen_tree_search_factor (k : Key) (p : Position) (v : Fin 3) (nd : Node) (x : Material)
   (hx : x.paused=none) :
   search (fun u => (pull k p ⟨v.val + 1, by omega⟩ u).run) p ⟨v.val + 1, by omega⟩ nd
     (limit ⟨v.val + 1,by omega⟩) 13 x =
     link (Frozen.rows k ⟨v.val, by omega⟩ (treeAt p ⟨v.val, by omega⟩) x.prior).run fun rs =>
       pausedTreeSearch k p v nd rs x:=by
 let lv : Layer:=⟨v.val + 1,by omega⟩
 let vl : Layer:=⟨v.val,by omega⟩
 have hne0 : lv ≠ 0:=fun e=>by have:=congrArg Fin.val e; dsimp only [lv] at this; omega
 have hlow : Frozen.lower lv=vl:=Fin.ext (by dsimp only [Frozen.lower,lv,vl]; omega)
 have hpos : ∃ n,limit lv=n + 1:=by
   have haux : ∀ w : Fin 3, ∃ n, limit ⟨w.val + 1, by omega⟩ = n + 1 := fun ⟨w, hw⟩ => by
     match w with
     | 0=>exact ⟨1008599,rfl⟩
     | 1=>exact ⟨1037499,rfl⟩
     | 2=>exact ⟨1533399,rfl⟩
     | _ + 3=>omega
   exact haux v
 obtain ⟨n,hn⟩:=hpos
 change search (fun u=>(pull k p lv u).run) p lv nd (limit lv) 13 x=_
 rw [hn,search]
 have hpull : (pull k p lv x).run =
     link (Frozen.rows k vl (treeAt p vl) x.prior).run fun rs =>
       link (advance (treeCursor vl (treeAt p vl) (rs.map Row.node))).run fun found =>
         .done (found.map fun y=>(pause x (.lower rs) y.1 y.2,nodes y.2)):=by
   unfold pull launch
   rw [hx,if_neg hne0,hlow]
   change link (link (Frozen.rows k vl (treeAt p vl) x.prior).run fun rs =>
     .done (Basis.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node)))
     (fun live=>link (advance live.2).run fun found =>
       .done (found.map fun y=>(pause x live.1 y.1 y.2,nodes y.2)))=_
   rw [link_assoc]
   rfl
 rw [hpull,link_assoc]
 congr 1; funext rs
 unfold pausedTreeSearch
 change _=search (fun u=>(pull k p lv u).run) p lv nd (limit lv) 13
   {x with paused:=some (.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node))}
 rw [hn,search]
 have hpull2 : (pull k p lv
     {x with paused:=some (.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node))}).run =
     link (advance (treeCursor vl (treeAt p vl) (rs.map Row.node))).run fun found =>
       .done (found.map fun y=>(pause x (.lower rs) y.1 y.2,nodes y.2)):=rfl
 rw [hpull2]
end A156.P2.Wire
end
end

