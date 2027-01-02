-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.FinCases
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvEmit
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch A156.LinkedDecode.Stage1
open A156.LinkedDecode.Stage2 A156.LinkedDecode.Branch A156.LinkedDecode.Header A156.LinkedDecode.Stage6
open A156.LinkedDecode.Stage78 A156.LinkedDecode.Emit
namespace A156.LinkedDecode
structure SavedCallee (s : MachineState) (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word) : Prop where
 s0 : s.getMem (word 0xfbc248)=s0v
 s1 : s.getMem (word 0xfbc240)=s1v
 s2 : s.getMem (word 0xfbc238)=s2v
 s3 : s.getMem (word 0xfbc230)=s3v
 s4 : s.getMem (word 0xfbc228)=s4v
 s5 : s.getMem (word 0xfbc220)=s5v
 s6 : s.getMem (word 0xfbc218)=s6v
 s7 : s.getMem (word 0xfbc210)=s7v
 s8 : s.getMem (word 0xfbc208)=s8v
 s9 : s.getMem (word 0xfbc200)=s9v
theorem SavedCallee.keep {s t : MachineState} {s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word}
    (h : SavedCallee s s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v)
    {lo hi : Nat} (out : Outside lo hi s t) (hdisj : hi ≤ 0xfbc200∨0xfbc250 ≤ lo) :
    SavedCallee t s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v:=by
  have hk : ∀ a : Nat,0xfbc200 ≤ a→ a < 0xfbc250→ t.getMem (word a)=s.getMem (word a):=by
    intro a ha1 ha2
    apply out
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨(hk 0xfbc248 (by omega) (by omega)).trans h.s0,
         (hk 0xfbc240 (by omega) (by omega)).trans h.s1,
         (hk 0xfbc238 (by omega) (by omega)).trans h.s2,
         (hk 0xfbc230 (by omega) (by omega)).trans h.s3,
         (hk 0xfbc228 (by omega) (by omega)).trans h.s4,
         (hk 0xfbc220 (by omega) (by omega)).trans h.s5,
         (hk 0xfbc218 (by omega) (by omega)).trans h.s6,
         (hk 0xfbc210 (by omega) (by omega)).trans h.s7,
         (hk 0xfbc208 (by omega) (by omega)).trans h.s8,
         (hk 0xfbc200 (by omega) (by omega)).trans h.s9⟩
structure MemWire (s : MachineState) (w : WireABI) : Prop where
 salt0 : s.getMem (word 0xfbc450)=w.salt0.toBitVec
 salt1 : s.getMem (word 0xfbc458)=w.salt1.toBitVec
 chainLo : ∀ k : Fin 131,s.getMem (word (0xfbc460 + 24 * k.val))=(w.chain k).lo.toBitVec
 chainHi : ∀ k : Fin 131,s.getMem (word (0xfbc468 + 24 * k.val))=(w.chain k).hi.toBitVec
 chainTop : ∀ k : Fin 131,s.getMem (word (0xfbc470 + 24 * k.val))=(w.chain k).top.toBitVec
 stream : ∀ i : Fin 66,s.getMem (word (0xfbd0c0 + 8 * i.val))=(w.stream ⟨i.val,by omega⟩).toBitVec
 matched : ∀ i : Fin 36,s.getByte (word (0xfbd2d0 + i.val))=(w.matched i).toBitVec
 nonce : ∀ i : Fin 5,s.getByte (word (0xfbd2f4 + i.val))=(w.nonce i).toBitVec
 quotLo : ∀ j : Fin 5,s.getMem (word (0xfbd300 + 16 * j.val))=(w.quotLo j).toBitVec
 quotHi : ∀ j : Fin 5,s.getMem (word (0xfbd308 + 16 * j.val))=(w.quotHi j).toBitVec

theorem DecodeConsts.keep {s t : MachineState} (h : DecodeConsts s)
    {lo hi : Nat} (out : Outside lo hi s t) (hhi : hi ≤ 0xfbd680) : DecodeConsts t:=by
  unfold DecodeConsts
  constructor
  · exact (out _ (Or.inr (by rw [word_toNat (by decide)]; omega))).trans h.1
  · exact (out _ (Or.inr (by rw [word_toNat (by decide)]; omega))).trans h.2
namespace Return
variable {verifyImage : Image} [slices : HasFull verifyImage]
instance {im : Image} [h : HasFull im] : HasDecode im :=
  ⟨Emit.codeAt_sub (verifyImage:=im) 0 85 (by decide)⟩
instance {im : Image} [h : HasFull im] : HasHeader im :=
  ⟨Emit.codeAt_sub (verifyImage:=im) 0 181 (by decide)⟩
instance {im : Image} [h : HasFull im] : HasChain im :=
  ⟨Emit.codeAt_sub (verifyImage:=im) 0 247 (by decide)⟩
instance {im : Image} [h : HasFull im] : HasStream im :=
  ⟨Emit.codeAt_sub (verifyImage:=im) 0 262 (by decide)⟩
def slice_epilogue : List (BitVec 32):=(fullSlice.drop 357).take 13
include slices in
theorem codeAt_epilogue : CodeAt verifyImage 0x3ad8#64 slice_epilogue:=Emit.codeAt_sub 357 13 (by decide)
shrincs_block blk_epilogue:=symRun {} slice_epilogue 0x3ad8#64 13
include slices in
theorem epilogue_run {s : MachineState} {retVal s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word}
    (hpc : s.pc=0x3ad8#64) (hsp : s.getReg .x2=word 0xfbc0b0)
    (ha2 : s.getReg .x12=retVal)
    (hsaved : SavedCallee s s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v) :
    ∃ t : MachineState,Steps verifyImage s 13 13 t ∧
      t.pc=0x1064#64 ∧
      t.getReg .x2=word 0xfbc250 ∧
      t.getReg .x10=retVal ∧
      t.getReg .x8=s0v ∧
      (∀ a,t.getMem a=s.getMem a):=by
  have hobl : blk_epilogue.res.obligs s:=by
    simp only [Result.obligs,blk_epilogue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp]
    decide +kernel
  have st : Steps verifyImage s 13 13 (blk_epilogue.res.toState s) :=
    Steps.of_eq (symRun_sound blk_epilogue (codeAt_epilogue (verifyImage:=verifyImage)) s hpc hobl) rfl rfl
  let t:=blk_epilogue.res.toState s
  have ht_pc : t.pc=0x1064#64:=rfl
  have ht_sp : t.getReg .x2=word 0xfbc250:=plus hsp 416#64
  have ht_a0 : t.getReg .x10=retVal:=ha2
  have ht_s0 : t.getReg .x8=s0v:=by
    change s.getMem (s.getReg .x2 + 408#64)=s0v
    rw [hsp]
    exact hsaved.s0
  exact ⟨t,st,ht_pc,ht_sp,ht_a0,ht_s0,fun _=>rfl⟩
include slices in
theorem malformed {s0 : MachineState} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word}
    (hsaved0 : SavedCallee s0 (word 0xfbc450) v1 v2 v3 v4 v5 v6 v7 v8 v9)
    (hload : Loaded s0) (hconsts0 : DecodeConsts s0)
  (sig : Bytes 2736) (hsig0 : Stored s0 80 sig) (hpad0 : s0.getMem (word 2816) = 0#64) (hbad : A156.Codec.decode sig=none) :
  ∃ t : MachineState,Steps verifyImage s0 10938 17331 t ∧
   t.pc=0x1064#64 ∧
   t.getReg .x2=word 0xfbc250 ∧
   t.getReg .x10=word 1 ∧
   t.getReg .x10 ≠ 0 ∧
   Outside 0xfbc0b0 0xfbc200 s0 t:=by
 obtain ⟨s1,st1,hp1⟩:=stage1_run (verifyImage:=verifyImage) hload hsig0 hpad0
 have hout01 : Outside 0xfbc0b0 0xfbc200 s0 s1:=Outside.mono hp1.out (by decide) (by decide)
 have hconsts1 : DecodeConsts s1:=hconsts0.keep hout01 (by decide)
 obtain ⟨s2,st2,hp2⟩:=stage2_run (verifyImage:=verifyImage) hp1 hconsts1
 have hout02 : Outside 0xfbc0b0 0xfbc200 s0 s2:=Outside.trans hout01 hp2.out
 have hconsts2 : DecodeConsts s2:=hconsts1.keep hp2.out (by decide)
 obtain ⟨s3,st3,hmem3,hmal,_⟩:=stage3_step (verifyImage:=verifyImage) hout01 hp2 hconsts2
 obtain ⟨hpc3,hsp3,ha2_3⟩:=hmal hbad
 have hout03 : Outside 0xfbc0b0 0xfbc200 s0 s3:=fun a ha=>(hmem3 a).trans (hout02 a ha)
 have hsaved3:=hsaved0.keep hout03 (Or.inl (by decide))
 obtain ⟨t,st_epi,ht_pc,ht_sp,ht_a0,_,ht_mem⟩:=epilogue_run (verifyImage:=verifyImage) hpc3 hsp3 ha2_3 hsaved3
 refine ⟨t,Steps.of_eq (st1.trans (st2.trans (st3.trans st_epi))) rfl rfl,
  ht_pc,ht_sp,ht_a0,by rw [ht_a0]; decide,fun a ha=>(ht_mem a).trans (hout03 a ha)⟩
include slices in
theorem valid_first {s0 : MachineState} (hload : Loaded s0) (hconsts0 : DecodeConsts s0)
  (sig : Bytes 2736) (hsig0 : Stored s0 80 sig) (hpad0 : s0.getMem (word 2816) = 0#64) {v : A156.Codec.CodecValue} (hok : A156.Codec.decode sig=some v) :
  ∃ s3 : MachineState,Steps verifyImage s0 10925 17318 s3 ∧
   Post3Valid s0 sig s3:=by
 obtain ⟨s1,st1,hp1⟩:=stage1_run (verifyImage:=verifyImage) hload hsig0 hpad0
 have hout01 : Outside 0xfbc0b0 0xfbc200 s0 s1:=Outside.mono hp1.out (by decide) (by decide)
 have hconsts1 : DecodeConsts s1:=hconsts0.keep hout01 (by decide)
 obtain ⟨s2,st2,hp2⟩:=stage2_run (verifyImage:=verifyImage) hp1 hconsts1
 have hconsts2 : DecodeConsts s2:=hconsts1.keep hp2.out (by decide)
 obtain ⟨s3,st3,_,_,hval⟩:=stage3_step (verifyImage:=verifyImage) hout01 hp2 hconsts2
 exact ⟨s3,Steps.of_eq (st1.trans (st2.trans st3)) rfl rfl,hval v hok⟩
private theorem emit_length (sig : Bytes 2736) : (A156.Codec.emit sig).length=2736:=by
 unfold A156.Codec.emit
 exact A156.Codec.octets_length _ _
private theorem decodeFromPasses_eq_toWireABI (sig : Bytes 2736) (v : A156.Codec.CodecValue)
  (hv : A156.Codec.decode sig=some v) :
  let src:=srcWord (A156.Codec.emit sig)
  let rp:=runPasses (initLimbs src)
  decodeFromPasses src rp.1 rp.2=some (toWireABI v):=by
 have hlen : (A156.Codec.emit sig).length=2736:=emit_length sig
 have hc:=decodeC_eq_map_decodeBytes (A156.Codec.emit sig)
 unfold decodeC at hc
 rw [if_neg (by omega)] at hc
 rw [Branch.decodeBytes_emit_eq sig,hv] at hc
 exact hc
include slices in
theorem valid {s0 : MachineState} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word}
    (hsaved0 : SavedCallee s0 (word 0xfbc450) v1 v2 v3 v4 v5 v6 v7 v8 v9)
    (hload : Loaded s0) (hconsts0 : DecodeConsts s0) (hdv : Divisor s0)
   (sig : Bytes 2736) (hsig0 : Stored s0 80 sig) (hpad0 : s0.getMem (word 2816) = 0#64) (v : A156.Codec.CodecValue) (hv : A156.Codec.decode sig=some v) :
   ∃ t : MachineState,Steps verifyImage s0 17650 24100 t ∧
     t.pc=0x1064#64 ∧
     t.getReg .x2=word 0xfbc250 ∧
     t.getReg .x10=0#64 ∧
     t.getReg .x8=word 0xfbc450 ∧
     (∀ a : Word,
       (a.toNat < 0xfbc0b0∨(0xfbc200 ≤ a.toNat∧a.toNat < 0xfbc450)∨0xfbd350 ≤ a.toNat)→
       t.getMem a=s0.getMem a) ∧
     MemWire t (toWireABI v):=by
 let src:=srcWord (A156.Codec.emit sig)
 let rp:=runPasses (initLimbs src)
 let tr:=R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat

 obtain ⟨s3,h03,hp3⟩:=valid_first (verifyImage:=verifyImage) hload hconsts0 sig hsig0 hpad0 hv
 obtain ⟨s5,h35,hp5⟩:=stage45_run (verifyImage:=verifyImage) hp3
 have hsig5 : Stored s5 80 sig :=
   hsig0.keep (fun k hk =>
     (hp5.out_hi _ (Or.inl (by rw [word_toNat (by omega)]; omega))).trans
       (hp5.out_lo _ (Or.inl (by rw [word_toNat (by omega)]; omega))))
 obtain ⟨s6,h56,hp6⟩:=stage6_run (verifyImage:=verifyImage) hp5 hsig5
 have hsig6 : Stored s6 80 sig :=
   hsig0.keep (fun k hk =>
     (hp6.out_hi _ (Or.inl (by rw [word_toNat (by omega)]; omega))).trans
       (hp6.out_lo _ (Or.inl (by rw [word_toNat (by omega)]; omega))))
 obtain ⟨s7,h67,h7_pc,h7_pres,h7_out,h7_st⟩:=stage7_run (verifyImage:=verifyImage) hp6 hsig6
 have hsig7 : Stored s7 80 sig :=
   hsig6.keep (fun k hk=>h7_out _ (Or.inl (by rw [word_toNat (by omega)]; omega)))

 have div7 : Divisor s7:=by
   unfold Divisor
   rw [h7_out _ (Or.inr (by decide)),hp6.out_hi _ (Or.inr (by decide)),hp6.out_lo _ (Or.inr (by decide))]
   exact hdv
 obtain ⟨sp,h7p,hpcp,pp,hpz,hq4,op,stp64,stp⟩:=last_word (verifyImage:=verifyImage) h7_pc
    ((h7_pres .x13 (by decide)).trans hp6.a3) ((h7_pres .x14 (by decide)).trans hp6.a4)
    ((h7_pres .x16 (by decide)).trans hp6.a6) hp6.tr_lt div7 hsig7 (h7_st 64 (by decide))
 have sigp : Stored sp 80 sig:=hsig7.keep (fun k hk=>op _ (Or.inl (by rw [word_toNat (by omega)];omega)))
 obtain ⟨u0,st0,hpc0,pr0,ou0,lo0,hi0⟩:=putQ0 (verifyImage:=verifyImage) hpcp
    ((pp .x13 (by decide)).trans ((h7_pres .x13 (by decide)).trans hp6.a3))
    ((pp .x14 (by decide)).trans ((h7_pres .x14 (by decide)).trans hp6.a4))
    ((pp .x7 (by decide)).trans ((h7_pres .x7 (by decide)).trans hp6.t2)) sigp
 have sig0 : Stored u0 80 sig:=sigp.keep (fun k hk=>ou0 _ (Or.inl (by rw [word_toNat (by omega)];omega)))
 obtain ⟨u1,st1,hpc1,pr1,ou1,lo1,hi1⟩:=putQ1 (verifyImage:=verifyImage) hpc0
    ((pr0 .x13 (by decide)).trans ((pp .x13 (by decide)).trans ((h7_pres .x13 (by decide)).trans hp6.a3)))
    ((pr0 .x14 (by decide)).trans ((pp .x14 (by decide)).trans ((h7_pres .x14 (by decide)).trans hp6.a4)))
    ((pr0 .x6 (by decide)).trans ((pp .x6 (by decide)).trans ((h7_pres .x6 (by decide)).trans hp6.t1))) sig0
 have sig1 : Stored u1 80 sig:=sig0.keep (fun k hk=>ou1 _ (Or.inl (by rw [word_toNat (by omega)];omega)))
 obtain ⟨u2,st2,hpc2,pr2,ou2,lo2,hi2⟩:=putQ2 (verifyImage:=verifyImage) hpc1
    ((pr1 .x13 (by decide)).trans ((pr0 .x13 (by decide)).trans ((pp .x13 (by decide)).trans ((h7_pres .x13 (by decide)).trans hp6.a3))))
    ((pr1 .x14 (by decide)).trans ((pr0 .x14 (by decide)).trans ((pp .x14 (by decide)).trans ((h7_pres .x14 (by decide)).trans hp6.a4))))
    ((pr1 .x5 (by decide)).trans ((pr0 .x5 (by decide)).trans ((pp .x5 (by decide)).trans ((h7_pres .x5 (by decide)).trans hp6.t0)))) sig1
 have sig2 : Stored u2 80 sig:=sig1.keep (fun k hk=>ou2 _ (Or.inl (by rw [word_toNat (by omega)];omega)))
 obtain ⟨u3,st3,hpc3,pr3,ou3,lo3,hi3⟩:=putQ3 (verifyImage:=verifyImage) hpc2
    ((pr2 .x13 (by decide)).trans ((pr1 .x13 (by decide)).trans ((pr0 .x13 (by decide)).trans ((pp .x13 (by decide)).trans ((h7_pres .x13 (by decide)).trans hp6.a3)))))
    ((pr2 .x14 (by decide)).trans ((pr1 .x14 (by decide)).trans ((pr0 .x14 (by decide)).trans ((pp .x14 (by decide)).trans ((h7_pres .x14 (by decide)).trans hp6.a4)))))
    ((pr2 .x17 (by decide)).trans ((pr1 .x17 (by decide)).trans ((pr0 .x17 (by decide)).trans ((pp .x17 (by decide)).trans ((h7_pres .x17 (by decide)).trans hp6.a7))))) sig2
 have sig3 : Stored u3 80 sig:=sig2.keep (fun k hk=>ou3 _ (Or.inl (by rw [word_toNat (by omega)];omega)))
 obtain ⟨u4,st4,hpc4,pr4,ou4,lo4,hi4⟩:=putQ4 (verifyImage:=verifyImage) hpc3
    ((pr3 .x13 (by decide)).trans ((pr2 .x13 (by decide)).trans ((pr1 .x13 (by decide)).trans ((pr0 .x13 (by decide)).trans ((pp .x13 (by decide)).trans ((h7_pres .x13 (by decide)).trans hp6.a3))))))
    ((pr3 .x14 (by decide)).trans ((pr2 .x14 (by decide)).trans ((pr1 .x14 (by decide)).trans ((pr0 .x14 (by decide)).trans ((pp .x14 (by decide)).trans ((h7_pres .x14 (by decide)).trans hp6.a4))))))
    ((pr3 .x16 (by decide)).trans ((pr2 .x16 (by decide)).trans ((pr1 .x16 (by decide)).trans ((pr0 .x16 (by decide)).trans hq4)))) sig3

 have h8b_out : Outside 0xfbd310 0xfbd330 u0 u2:=
   (ou1.mono (Nat.le_refl _) (by decide)).trans (ou2.mono (by decide) (Nat.le_refl _))
 have h8c_out : Outside 0xfbd330 0xfbd350 u2 u4:=
   (ou3.mono (Nat.le_refl _) (by decide)).trans (ou4.mono (by decide) (Nat.le_refl _))
 have h8a_out : ∀ a : Word,(a.toNat < 0xfbd2c0∨(0xfbd2d0 ≤ a.toNat∧a.toNat < 0xfbd300)∨0xfbd310 ≤ a.toNat)→
      u0.getMem a=s7.getMem a:=fun a ha => (ou0 a (by omega)).trans (op a (by omega))
 have hout_3_8c : Outside 0xfbc450 0xfbd350 s3 u4:=by
   intro a ha
   have h4:=h8c_out a (by omega)
   have h3:=h8b_out a (by omega)
   have h2:=h8a_out a (by omega)
   have h1:=h7_out a (by omega)
   have h0:=hp6.out_hi a (by omega)
   exact h4.trans (h3.trans (h2.trans (h1.trans h0)))
 have hsaved8c :=
   (hsaved0.keep hp6.out_lo (Or.inl (by decide))).keep hout_3_8c (Or.inr (by decide))

 obtain ⟨t,hep,ht_pc,ht_sp,ht_a0,ht_s0,ht_mem⟩:=epilogue_run (verifyImage:=verifyImage) hpc4
    ((pr4 .x2 (by decide)).trans ((pr3 .x2 (by decide)).trans ((pr2 .x2 (by decide)).trans ((pr1 .x2 (by decide)).trans ((pr0 .x2 (by decide)).trans ((pp .x2 (by decide)).trans ((h7_pres .x2 (by decide)).trans hp6.sp)))))))
    ((pr4 .x12 (by decide)).trans ((pr3 .x12 (by decide)).trans ((pr2 .x12 (by decide)).trans ((pr1 .x12 (by decide)).trans ((pr0 .x12 (by decide)).trans hpz)))))
    hsaved8c
 have hsteps : Steps verifyImage s0 17650 24100 t :=
   Steps.of_eq (h03.trans (h35.trans (h56.trans (h67.trans (h7p.trans
     (st0.trans (st1.trans (st2.trans (st3.trans (st4.trans hep)))))))))) rfl rfl
 have hlen : (A156.Codec.emit sig).length=2736:=emit_length sig
 obtain ⟨hv2,hv01,_,hd⟩:=runPasses_final_trailer (A156.Codec.emit sig) hlen
 have hfp:=decodeFromPasses_eq_toWireABI sig v hv
 have htr_eq : rp.2.getD 167 0 + 163 * (rp.1.getD 0 0 + R1R2.Wire.base * rp.1.getD 1 0)=tr:=by
   unfold rp src
   rw [hv01,hd 167 (by decide),← A156.Codec.load_value _ hlen]
   exact R1R2.Wire.trailer_join _
 have hcond : ¬ (rp.1.getD 2 0 ≠ 0∨tr ≥ R1R2.Wire.side):=by
   have hz : rp.1.getD 2 0=0:=hv2
   have hlt : tr < R1R2.Wire.side:=hp6.tr_lt
   omega
 have hw_eq : toWireABI v =
     (let n0 := tr % 8; let t1 := tr / 8
      let n1:=t1 % 7; let t2:=t1 / 7
      let n2:=t2 % 8; let t3:=t2 / 8
      let n3:=t3 % 11; let t4:=t3 / 11
      let n4:=t4 % 25; let t5:=t4 / 25
      let qhi0:=t5 % 1212; let t6:=t5 / 1212
      let qhi1:=t6 % 206; let t7:=t6 / 206
      let qhi2:=t7 % 194; let t8:=t7 / 194
      let qhi3:=t8 % 206; let qhi4:=t8 / 206
      { salt0 := getU64 src 0
        salt1:=getU64 src 64 &&& mask64 33
        chain:=fun i =>
          let bp:=97 + 121 * i.val
          let h : UInt64:=UInt64.ofNat (rp.2.getD i.val 0)
          { lo := getU64 src bp
            hi:=(getU64 src (bp + 64) &&& mask64 57) ||| ((h &&& 0x7f) <<< 57)
            top:=h >>> 7 }
        stream:=fun w =>
          if w.val < 64 then getU64 src (15948 + 64 * w.val)
          else if w.val = 64 then getU64 src 20044 &&& mask64 59
          else 0
        matched:=fun i=>UInt8.ofNat (rp.2.getD (131 + i.val) 0)
        nonce := fun k => match k.val with
          | 0=>UInt8.ofNat n0
          | 1=>UInt8.ofNat n1
          | 2=>UInt8.ofNat n2
          | 3=>UInt8.ofNat n3
          | _=>UInt8.ofNat n4
        quotLo := fun k => match k.val with
          | 0=>getU64 src 20103
          | 1=>getU64 src 20187
          | 2=>getU64 src 20291
          | 3=>getU64 src 20395
          | _=>getU64 src 20499
        quotHi := fun k => match k.val with
          | 0=>(getU64 src 20167 &&& mask64 20) ||| (UInt64.ofNat qhi0 <<< 20)
          | 1=>(getU64 src 20251 &&& mask64 40) ||| (UInt64.ofNat qhi1 <<< 40)
          | 2=>(getU64 src 20355 &&& mask64 40) ||| (UInt64.ofNat qhi2 <<< 40)
          | 3=>(getU64 src 20459 &&& mask64 40) ||| (UInt64.ofNat qhi3 <<< 40)
          | _=>(getU64 src 20563 &&& mask64 40) ||| (UInt64.ofNat qhi4 <<< 40) }):=by
   dsimp only [decodeFromPasses] at hfp
   rw [htr_eq,if_neg hcond] at hfp
   exact (Option.some.inj hfp).symm
 have hd2 : tr / 8 / 7=tr / 56:=by rw [Nat.div_div_eq_div_mul]
 have hd3 : tr / 8 / 7 / 8=tr / 448:=by rw [hd2,Nat.div_div_eq_div_mul]
 have hd4 : tr / 8 / 7 / 8 / 11=tr / 4928:=by rw [hd3,Nat.div_div_eq_div_mul]
 have hd5 : tr / 8 / 7 / 8 / 11 / 25=tr / 123200:=by rw [hd4,Nat.div_div_eq_div_mul]
 have hd6 : tr / 8 / 7 / 8 / 11 / 25 / 1212=tr / 149318400:=by rw [hd5,Nat.div_div_eq_div_mul]
 have hd7 : tr / 8 / 7 / 8 / 11 / 25 / 1212 / 206=tr / 30759590400:=by rw [hd6,Nat.div_div_eq_div_mul]
 have hd8 : tr / 8 / 7 / 8 / 11 / 25 / 1212 / 206 / 194=tr / 5967360537600:=by rw [hd7,Nat.div_div_eq_div_mul]
 have hd9 : tr / 8 / 7 / 8 / 11 / 25 / 1212 / 206 / 194 / 206=tr / 1229276270745600:=by rw [hd8,Nat.div_div_eq_div_mul]
 have hkeep_6_t : ∀ a : Word,a.toNat < 0xfbd0c0→ t.getMem a=s6.getMem a:=by
   intro a ha
   exact (ht_mem a).trans ((h8c_out a (Or.inl (by omega))).trans
     ((h8b_out a (Or.inl (by omega))).trans ((h8a_out a (Or.inl (by omega))).trans
       (h7_out a (Or.inl (by omega))))))
 have hkeep_byte_6_t : ∀ a : Word,0xfbd2d0 ≤ a.toNat→ a.toNat < 0xfbd300→ t.getByte a=s6.getByte a:=by
   intro a h1 h2
   have hm : t.getMem (alignToDword a)=s6.getMem (alignToDword a):=by
     have ha8 : (alignToDword a).toNat=a.toNat - a.toNat % 8:=alignToDword_toNat a
     exact (ht_mem _).trans ((h8c_out _ (Or.inl (by omega))).trans
       ((h8b_out _ (Or.inl (by omega))).trans ((h8a_out _ (Or.inr (Or.inl (by omega)))).trans
         (h7_out _ (Or.inr (by omega))))))
   simp only [MachineState.getByte,hm]
 refine ⟨t,hsteps,ht_pc,ht_sp,ht_a0,ht_s0,?_,?_⟩
 · intro a ha
   have h1 : t.getMem a=u4.getMem a:=ht_mem a
   have h2 : u4.getMem a=s3.getMem a:=hout_3_8c a (by omega)
   have h3 : s3.getMem a=s0.getMem a:=hp6.out_lo a (by omega)
   exact h1.trans (h2.trans h3)
 · rw [hw_eq]
   refine {
     salt0:=(hkeep_6_t (word 0xfbc450) (by decide)).trans hp6.salt0
     salt1:=(hkeep_6_t (word 0xfbc458) (by decide)).trans hp6.salt1
     chainLo:=fun k=>(hkeep_6_t (word (0xfbc460 + 24 * k.val)) (by rw [word_toNat (by omega)]; omega)).trans (hp6.chainLo k)
     chainHi:=fun k=>(hkeep_6_t (word (0xfbc468 + 24 * k.val)) (by rw [word_toNat (by omega)]; omega)).trans (hp6.chainHi k)
     chainTop:=fun k=>(hkeep_6_t (word (0xfbc470 + 24 * k.val)) (by rw [word_toNat (by omega)]; omega)).trans (hp6.chainTop k)
     stream:=fun i=>by
       by_cases h64 : i.val < 64
       · simp only [h64,↓reduceIte]
         have e:=(ht_mem (word (0xfbd0c0 + 8 * i.val))).trans
           ((h8c_out _ (Or.inl (by rw [word_toNat (by omega)]; omega))).trans
             ((h8b_out _ (Or.inl (by rw [word_toNat (by omega)]; omega))).trans
               (h8a_out _ (Or.inl (by rw [word_toNat (by omega)]; omega)))))
         exact e.trans (h7_st i.val (by omega))
       · by_cases heq64 : i.val = 64
         · simp only [h64, heq64, ↓reduceIte]
           change t.getMem (word 0xfbd2c0) = (getU64 src 20044 &&& mask64 59).toBitVec
           exact (ht_mem _).trans ((h8c_out _ (Or.inl (by decide))).trans
             ((h8b_out _ (Or.inl (by decide))).trans ((ou0 _ (Or.inl (by decide))).trans stp64)))
         · have heq65 : i.val=65:=by omega
           simp only [heq65]
           change t.getMem (word 0xfbd2c8)=0#64
           exact (ht_mem _).trans ((h8c_out _ (Or.inl (by decide))).trans
             ((h8b_out _ (Or.inl (by decide))).trans ((ou0 _ (Or.inl (by decide))).trans stp)))
     matched:=fun i=>by
       exact (hkeep_byte_6_t (word (0xfbd2d0 + i.val))
         (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega)).trans (hp6.matched i)
     nonce:=fun i=>by
       fin_cases i
       · exact (hkeep_byte_6_t (word 0xfbd2f4) (by decide) (by decide)).trans hp6.nonces.1
       · exact (hkeep_byte_6_t (word 0xfbd2f5) (by decide) (by decide)).trans hp6.nonces.2.1
       · rw [show 0xfbd2f4 + 2 = 0xfbd2f6 by decide]
         exact ((hkeep_byte_6_t (word 0xfbd2f6) (by decide) (by decide)).trans hp6.nonces.2.2.1).trans (by simp [hd2]; rfl)
       · rw [show 0xfbd2f4 + 3 = 0xfbd2f7 by decide]
         exact ((hkeep_byte_6_t (word 0xfbd2f7) (by decide) (by decide)).trans hp6.nonces.2.2.2.1).trans (by simp [hd3]; rfl)
       · rw [show 0xfbd2f4 + 4 = 0xfbd2f8 by decide]
         exact ((hkeep_byte_6_t (word 0xfbd2f8) (by decide) (by decide)).trans hp6.nonces.2.2.2.2).trans (by simp [hd4]; rfl)
     quotLo:=fun j=>by
       fin_cases j
       · exact (ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans ((ou2 _ (Or.inl (by decide))).trans ((ou1 _ (Or.inl (by decide))).trans lo0))))
       · exact (ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans ((ou2 _ (Or.inl (by decide))).trans lo1)))
       · exact (ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans lo2))
       · exact (ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans lo3)
       · exact (ht_mem _).trans lo4
     quotHi:=fun j=>by
       fin_cases j
       · exact ((ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans ((ou2 _ (Or.inl (by decide))).trans ((ou1 _ (Or.inl (by decide))).trans hi0))))).trans (by simp [hd5]; rfl)
       · exact ((ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans ((ou2 _ (Or.inl (by decide))).trans hi1)))).trans (by simp [hd6]; rfl)
       · exact ((ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans ((ou3 _ (Or.inl (by decide))).trans hi2))).trans (by simp [hd7]; rfl)
       · exact ((ht_mem _).trans ((ou4 _ (Or.inl (by decide))).trans hi3)).trans (by simp [hd8]; rfl)
       · exact ((ht_mem _).trans hi4).trans (by simp [hd9]; rfl)
   }
end Return
end A156.LinkedDecode
end Alternative2739
