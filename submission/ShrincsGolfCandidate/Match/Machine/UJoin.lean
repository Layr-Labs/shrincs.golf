-- Modified 2026-12-19 (Yukon, size trim): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, signer 2B): `WalkSharedAt` also places the fold walk pair (`Trace.Compact.walkWords`).
-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the shared walk words (walkWords) and the signer stub (WalkSharedAt); the lower search enters through the walk entry (+1 step per try, price 90).
-- Modified 2026-12-19 (Yukon, signer G): `Linked.hole` is the first 101 words (`holeHead`); the 43 nops are the image's hole for the generators.
-- Modified 2026-12-18 (Yukon, signer S): the lower search runs the selector's walk at 0x3238; the 144 words at 0x20f4 hold the entry jump, the chains block and the two exit dispatchers (`holeCode`); `linked` takes `hw`, the shared walk in `rest`.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrGo
import ShrincsGolfCandidate.Match.Machine.SrSum


namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem fill_advance {β : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} :
    ∀ (f : Nat) (h : HalfP), PathInv (fun y : Bool × HalfP =>
      h.s ≤ y.2.s ∧ (h.q = [] → y.2.q ≠ [] → h.s < y.2.s)) (fillP β nl nr f h)
  | 0, h => ⟨le_rfl, fun e ne => absurd e ne⟩
  | f + 1, h => by
    rw [fillP]
    split_ifs
    · exact ⟨le_rfl, fun e ne => absurd e ne⟩
    all_goals
      refine PathInv.bind (path_triv _) fun y _ => ?_
      obtain ⟨ok, st⟩ := y
      dsimp only
      split
      · refine PathInv.mono (fill_advance f _) fun y hy => ?_
        have h1 := hy.1
        dsimp only at h1
        exact ⟨by omega, fun _ _ => by omega⟩
      · exact ⟨le_rfl, fun e ne => absurd e ne⟩


abbrev fP (i : Nat) : Word := SG_PC_ms_far + BitVec.ofNat 64 (4 * i)
abbrev usP (i : Nat) : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * i)
abbrev usC (i n : Nat) : List (BitVec 32) := (CODE_u_stop.drop i).take n

shrincs_block f0 := symRun {} ((CODE_SG_ms_far.drop 0).take 1) (fP 0) 60
shrincs_block f1 := symRun {} [0x16d0206f#32] (fP 1) 60
shrincs_block f2 := symRun {} ((CODE_SG_ms_far.drop 2).take 1) (fP 2) 60
shrincs_block sC := symRun {} (usC 7 2) (usP 7) 60
shrincs_block sD := symRun {} (usC 9 5) (usP 9) 60
shrincs_block sE := symRun {} (usC 14 1) (usP 14) 60
theorem far_run (i : Nat) (hi : i = 0 ∨ i = 2) (s : MachineState) (hpc : s.pc = ad (SG_PC_ms_search - 80#64) i) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if i = 0 then SG_PC_u1_offers else usP 9) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ i < 3, ad (SG_PC_ms_search - 80#64) i = fP i := by decide
  rw [e i (by omega)] at hpc
  rcases hi with rfl | rfl
  · exact ⟨_, symRun_sound f0 (CodeAt.sub codeAt_SG_ms_far 0 1 (by decide)) s hpc (by simp [Result.obligs, f0.res, Oblig.all]), by simp only [Result.toState_pc, f0.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_sound f2 (CodeAt.sub codeAt_SG_ms_far 2 1 (by decide)) s hpc (by simp [Result.obligs, f2.res, Oblig.all]), by simp only [Result.toState_pc, f2.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
theorem stop_word : (CODE_SG_ms_far.drop 1).take 1 = [0x16d0206f#32] := by decide

theorem stop_jump (s : MachineState) (hpc : s.pc = ad (SG_PC_ms_search - 80#64) 1) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = ufP ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc := CodeAt.sub codeAt_SG_ms_far 1 1 (by decide)
  rw [stop_word] at hc
  exact ⟨_, symRun_sound f1 hc s hpc (by simp [Result.obligs, f1.res, Oblig.all]),
    by simp only [Result.toState_pc, f1.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

theorem clean_run (s : MachineState) (hpc : s.pc = usP 9) (state : ub s 144 = 1#64) :
    ∃ t, t.pc = ad SG_PC_ms_search 83 ∧ Steps signImage s 6 6 t ∧
    RegsPreserved [.x5, .x6, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have q1 : Steps signImage s 5 5 _ := symRun_sound sD (CodeAt.sub codeAt_SG_u_stop 9 5 (by decide)) s hpc (by simp [Result.obligs, sD.res, Oblig.all])
  have p1 : (sD.res.toState s).pc = if ub s 144 = 2#64 then usP 15 else usP 14 := by
    simp only [Result.toState_pc, sD.res, E.eval, CmpOp.eval, beq_iff_eq]
    change (if ub s 144 = 2#64 then _ else _) = _
    exact congrArg₂ (ite _) (by decide) (by decide)
  have r1 : RegsPreserved [.x5, .x6, .x27] s (sD.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (sD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize sD.res.toState s = u at *
  rw [if_neg (by rw [state]; decide)] at p1
  refine ⟨_, ?_, q1.trans (symRun_sound sE (CodeAt.sub codeAt_SG_u_stop 14 1 (by decide)) u p1
    (by simp [Result.obligs, sE.res, Oblig.all])),
    r1.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
  simp only [Result.toState_pc, sE.res, E.eval] <;> decide

theorem fail_run (s : MachineState) (hpc : s.pc = ufP) : ∃ t, t.pc = ad SG_PC_ms_search 346 ∧ t.getReg .x10 = 0#64 ∧ Steps signImage s 2 2 t ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, by simp only [Result.toState_pc, sC.res, E.eval] <;> decide, rfl, symRun_sound sC (CodeAt.sub codeAt_SG_u_stop 7 2 (by decide)) s hpc (by simp [Result.obligs, sC.res, Oblig.all]),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩


abbrev mvCl : List Reg := [.x5, .x6, .x9, .x10, .x27]

structure Mv (p : Nat) (s t : MachineState) : Prop where
  run : ∃ k ≤ 16, Steps signImage s k k t
  pc : t.pc = ad SG_PC_ms_search p
  regs : RegsPreserved mvCl s t
  mem : MemEqOutside [(UB + 144, UB + 152)] s t

variable {T : Tab} {U : Up}

structure Flg (T : Tab) (s : MachineState) : Prop where
  env : Env T s
  tb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb
  fl : T.w 0 3 = 1#64

theorem Flg.four {s : MachineState} (f : Flg T s) (hT : TabOK T) : Ok (s.getReg .x2 + 104#64) ∧ s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 T.tb ∧ Ok (BitVec.ofNat 64 T.tb + 24#64) ∧
    ¬ s.getMem (BitVec.ofNat 64 T.tb + 24#64) = 0#64 := by
  have hF := hT.F
  have ht := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e : s.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [f.env.sp]; exact ad8 _ _
  have e' : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  rw [e, e']
  exact ⟨ok (by omega) (by omega), f.tb, ok (by omega) (by omega), by rw [show s.getMem (BitVec.ofNat 64 (T.tb + 24)) = T.w 0 3 from f.env.tab 0 (by omega) 3 (by decide), f.fl]; decide⟩

theorem mvStop (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad SG_PC_ms_search 116) :
    ∃ t, Mv 346 s t ∧ t.getReg .x10 = 0#64 ∧ Steps signImage s 7 7 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goS (Or.inr srAtU) s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  obtain ⟨s2, q2, p2, r2, m2⟩ := stop_jump s1 q1.pc
  obtain ⟨s3, p3, e3, q3, r3, m3⟩ := fail_run s2 p2
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  have run : Steps signImage s 7 7 s3 := (q1.run.trans q2).trans q3
  have mem := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  exact ⟨s3, ⟨⟨7, by decide, run⟩, p3, R, fun a _ => mem a⟩, e3, run, mem⟩

theorem mvClean (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad SG_PC_ms_search 82) :
    ub s 144 = 1#64 → ∃ t, Mv 83 s t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb := by
  intro state
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goP (Or.inr srAtU) s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  rw [o2] at e9
  obtain ⟨s2, q2, p2, r2, m2⟩ := far_run 2 (by decide) s1 q1.pc
  have e : ub s2 144 = 1#64 := (m2 _).trans ((m1 _).trans state)
  obtain ⟨s3, p3, q3, r3, m3⟩ := clean_run s2 p2 e
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  have e9' := (r3 _ (by decide)).trans ((r2 _).trans e9)
  exact ⟨s3, ⟨⟨11, by decide, (q1.run.trans q2).trans q3⟩, p3, R,
    fun a _ => (m3 a).trans ((m2 a).trans (m1 a))⟩, e9'⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive.Link Packed
open ShrincsGolfCandidate.S2795.Machine.Specs


def hitCode := CODE_u_hit.take 11 ++ [0x00128c93#32,0x00130c13#32]

set_option maxRecDepth 20000

abbrev walkPC : Word := 0x3238#64

def chainsWords : List (BitVec 32) := [
  0x00002537#32,0x5e050513#32,0x000285b7#32,0x00001637#32,0x26060613#32,
  0x00000693#32,0x01500713#32,0x03600793#32,0x00100813#32,0x0e0000ef#32,
  0x0001a2b7#32,0x0482b603#32,0x00860613#32,0x00000693#32,0x01600713#32,
  0x02b00793#32,0x00200813#32,0x0c0000ef#32,0x0001a2b7#32,0x0502b603#32,
  0x00860613#32,0x00000693#32,0x01500713#32,0x03600793#32,0x00100813#32,
  0x0a0000ef#32,0x000012b7#32,0x1002b583#32,0x3b200293#32,0x025585b3#32,
  0x0001a2b7#32,0x0582b603#32,0x00860613#32,0x00000693#32,0x01600713#32,
  0x001007b7#32,0x006f2837#32,0x78080813#32,0x00063283#32,0x02a00313#32,
  0x0062b3b3#32,0x407003b3#32,0x40530333#32,0x00737333#32,0x00658333#32,
  0x00431393#32,0x007783b3#32,0x00635293#32,0x00329293#32,0x005802b3#32,
  0x0003be03#32,0x0083be83#32,0x0002bf03#32,0x006f5f33#32,0x001f7f13#32,
  0x01c53023#32,0x01d53423#32,0x01e53823#32,0x02b58593#32,0x02050513#32,
  0x00860613#32,0x00168693#32,0xfae6e0e3#32,0x000022b7#32,0x9dc28067#32,
  0x0106b2b3#32,0x405782b3#32,0xfff28313#32,0x00063383#32,0x0063be33#32,
  0x41c00e33#32,0x40730333#32,0x01c37333#32,0x00431393#32,0x00331e13#32,
  0x01c383b3#32,0x007583b3#32,0x0003be03#32,0x0083be83#32,0x0103bf03#32,
  0x01c53023#32,0x01d53423#32,0x01e53823#32,0x00429393#32,0x00329e13#32,
  0x01c383b3#32,0x007585b3#32,0x02050513#32,0x00860613#32,0x00168693#32,
  0xf8e6eee3#32,0x00008067#32]

def missCode : List (BitVec 32) := [0x00fa0cb7#32,0x0d916463#32,0x00000c13#32,0x00000c93#32,0x2100106f#32]
def acceptCode : List (BitVec 32) := [0x00fa0337#32,0x0a616e63#32,0x2040106f#32]
def holeHead : List (BitVec 32) := 0x2ec0106f#32 :: (chainsWords ++ (missCode ++ acceptCode))
def holeCode : List (BitVec 32) := holeHead ++ List.replicate 43 0x00000013#32
abbrev stubPC : Word := 0x3a40#64
def sharedCode : List (BitVec 32) := walkWords 0x6640006f#32 ++ [0xdf1fe06f#32,0x00000c93#32,0xdfdfe06f#32]

def stubWords : List (BitVec 32) := walkStubCode ++ walkPreCode ++ [0x991ff06f#32]

def WalkSharedAt (rest : List (BitVec 32)) (k : Nat) : Prop :=
  (rest.drop k).take 147 = sharedCode ∧ (rest.drop (k+514)).take 5 = stubWords ∧
    (rest.drop (k+958)).take 63 = Survive.Fold91.Trace.Compact.walkWords

theorem WalkSharedAt.shift {X rest : List (BitVec 32)} {a b : Nat}
    (e : ∀ i, X.drop (i+a) = rest.drop (i+b)) (h : WalkSharedAt rest b) : WalkSharedAt X a := by
  unfold WalkSharedAt at *
  have e0 := e 0
  have e1 := e 514
  have e2 := e 958
  simp only [Nat.zero_add] at e0
  rw [e0, show a+514 = 514+a by omega, e1, show 514+b = b+514 by omega,
    show a+958 = 958+a by omega, e2, show 958+b = b+958 by omega]
  exact h

theorem hole_length : holeCode.length = 144 := rfl
theorem shared_length : sharedCode.length = 147 := by
  simp only [sharedCode,List.length_append,walk_words_length,List.length_cons,List.length_nil]

def exits (main scan : BitVec 32) : Exits :=
  ⟨main,0x00018067,0xff418067,0xdb418067,scan⟩

def body (fail twin : BitVec 32) (rest : List (BitVec 32)) :=
  holeCode ++ ([0x00000513#32,fail,0xba1ff1ef#32] ++ (hitCode ++ (twin :: rest)))

abbrev stopPC : Word := 0x2334#64
abbrev outPC : Word := 0x2338#64
abbrev pickPC : Word := 0x2340#64
abbrev twinPC : Word := 0x2374#64
abbrev nextPC : Word := 0x2378#64

structure Linked (im : Image) : Prop where
  offers : PartnersAt im
  hole : CodeAt im restPC holeHead
  shared : CodeAt im walkPC sharedCode
  stub : CodeAt im stubPC stubWords
  start : CodeAt im (restPC+584) [0xba1ff1ef#32]
  stop : CodeAt im stopPC [0x00000513#32]
  hit : CodeAt im pickPC hitCode
  again : CodeAt im (u1P 44) [0xdb418067#32]
  won : CodeAt im (startPC+4) [0x00018067#32]
  lost : CodeAt im (startPC+8) [0xff418067#32]
  
  jumps : ∀ s : MachineState,
    (s.pc = hitPC → Steps im s 1 1 (s.setPC (startPC+4))) ∧
    (s.pc = failPC → Steps im s 1 1 (s.setPC (startPC+8)))

section
variable (resume batch : List (BitVec 32)) (main scan fail twin : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := packedImage resume batch (exits main scan) (body fail twin rest) extra

theorem body_length : (body fail twin rest).length = 161 + rest.length := by
  simp only [body,List.length_append,hole_length,show hitCode.length = 13 from rfl,
    List.length_cons,List.length_nil]
  omega

theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main scan fail twin rest extra).byteSize =
      131400 + 4*rest.length + extra.length := by
  rw [image,packed_size _ _ _ _ _ space,body_length]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 131400 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main scan fail twin rest extra).Valid ⟨2754⟩ layout69 := by
  apply packed_valid _ _ _ _ _ space he ha
  rw [body_length]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 725+rest.length < 2^32)
    (hw : WalkSharedAt rest 944) :
    let im := image resume batch main scan fail twin rest extra
    Linked im ∧ CodeAt im startPC [main] ∧ CodeAt im (scanPC+112) [scan] ∧
    CodeAt im outPC [fail] ∧ CodeAt im twinPC [twin] ∧ CodeAt im nextPC rest := by
  have len := body_length fail twin rest
  obtain ⟨ho,slots,again,_,sc,_,_,code,_⟩ :=
    packed_code resume batch (exits main scan) (body fail twin rest) extra space (by omega)
  have bd : 427+(signPost (exits main scan) (body fail twin rest)).length < 2^32 := by
    rw [post_length]; omega
  have jumps := offer_jumps _ _ extra (fallback_length resume batch space) bd
  have hl : 944 + 147 ≤ rest.length := by
    have e := congrArg List.length hw.1
    simp only [List.length_take,List.length_drop,shared_length] at e
    omega
  have sh : CodeAt (image resume batch main scan fail twin rest extra) walkPC sharedCode := by
    have a := CodeAt.sub code (161+944) 147 (by omega)
    rw [show (body fail twin rest).drop (161+944) = rest.drop 944 from rfl,hw.1] at a
    exact a
  have st : CodeAt (image resume batch main scan fail twin rest extra) stubPC stubWords := by
    have hl' : 1458 + 5 ≤ rest.length := by
      have e := congrArg List.length hw.2.1
      simp only [List.length_take,List.length_drop,show stubWords.length = 5 from rfl] at e
      omega
    have a := CodeAt.sub code (161+1458) 5 (by omega)
    rw [show (body fail twin rest).drop (161+1458) = rest.drop 1458 from rfl,hw.2.1] at a
    exact a
  refine ⟨⟨ho,CodeAt.sub code 0 101 (by omega),sh,st,CodeAt.sub code 146 1 (by omega),
    CodeAt.sub code 144 1 (by omega),CodeAt.sub code 147 13 (by omega),again,
    CodeAt.sub slots 1 1 (by simp),CodeAt.sub slots 2 1 (by simp),fun s => (jumps s).2⟩,
    CodeAt.sub slots 0 1 (by simp),sc,CodeAt.sub code 145 1 (by omega),
    CodeAt.sub code 160 1 (by omega),?_⟩
  have a := CodeAt.sub code 161 rest.length (by omega)
  rw [show (body fail twin rest).drop 161 = rest from rfl,List.take_length] at a
  exact a
end

variable {im : Image} {s : MachineState}

shrincs_block sMissJ := symRun {} [0xdf1fe06f#32] 0x3478#64 1
shrincs_block sAccJ := symRun {} [0xdfdfe06f#32] 0x3480#64 1
shrincs_block sMissT := symRun {} (missCode.take 2) 0x2268#64 2
shrincs_block sMissZ := symRun {} (missCode.drop 2) 0x2270#64 3
shrincs_block sAccT := symRun {} (acceptCode.take 2) 0x227c#64 2
shrincs_block sAccZ := symRun {} (acceptCode.drop 2) 0x2284#64 1

private theorem jump1 {p q : Word} {w : BitVec 32} {r : Result} (hr : symRun {} [w] p 1 = some r)
    (hs : r.steps = 1) (hy : r.cycles = 1) (tg : ∀ s, (r.toState s).pc = q)
    (rp : regFilePreserved [] r.st.regs = true) (mm : r.st.mem = [])
    (ob : ∀ s, r.obligs s) (j : CodeAt im p [w]) (pc : s.pc = p) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = q ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have q1 := symRun_sound hr j s pc (ob s)
  rw [hs, hy] at q1
  exact ⟨_, q1, tg s, SymState.regsPreserved rp s _, SymState.memEq_of_nil mm s _⟩

theorem miss_lower (j : CodeAt im 0x3478 [0xdf1fe06f#32]) (d : CodeAt im 0x2268 missCode)
    (pc : s.pc = 0x3478) (lt : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2334 ∧ RegsPreserved [.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,q1,p1,r1,m1⟩ := jump1 (q := 0x2268#64) sMissJ rfl rfl
    (fun s => by simp only [Result.toState_pc, sMissJ.res, E.eval]) rfl rfl
    (fun s => trivial) j pc
  have q2 := symRun_sound sMissT (CodeAt.sub d 0 2 (by decide)) u p1 trivial
  have p2 : (sMissT.res.toState u).pc = 0x2334#64 := by
    have h : (u.getReg .x2).ult 0xfa0000#64 = true := by rw [r1 .x2 (by decide)]; exact lt
    simp only [Result.toState_pc, sMissT.res, E.eval, CmpOp.eval, h, if_true]
  exact ⟨_, q1.trans q2, p2, r1.trans (SymState.regsPreserved (clob := [.x25]) rfl u _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩


theorem miss_top (j : CodeAt im 0x3478 [0xdf1fe06f#32]) (d : CodeAt im 0x2268 missCode)
    (pc : s.pc = 0x3478) (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3488 ∧ t.getReg .x24 = 0 ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,q1,p1,r1,m1⟩ := jump1 (q := 0x2268#64) sMissJ rfl rfl
    (fun s => by simp only [Result.toState_pc, sMissJ.res, E.eval]) rfl rfl
    (fun s => trivial) j pc
  have q2 := symRun_sound sMissT (CodeAt.sub d 0 2 (by decide)) u p1 trivial
  have p2 : (sMissT.res.toState u).pc = 0x2270#64 := by
    have h : (u.getReg .x2).ult 0xfa0000#64 = false := by rw [r1 .x2 (by decide), sp]; decide
    simp only [Result.toState_pc, sMissT.res, E.eval, CmpOp.eval, h, Bool.false_eq_true, if_false]
  have r2 : RegsPreserved [.x25] u (sMissT.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (sMissT.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize sMissT.res.toState u = v at *
  have q3 := symRun_sound sMissZ (CodeAt.sub d 2 3 (by decide)) v p2 trivial
  refine ⟨_, (q1.trans q2).trans q3, ?_, ?_, ?_,
    ((r1.trans r2 (c := [.x25]) (by decide) (by decide)).trans (SymState.regsPreserved (clob := [.x24,.x25]) rfl v _)
      (by decide) (by decide)),
    fun a => (SymState.memEq_of_nil rfl v _ a).trans ((m2 a).trans (m1 a))⟩
  · simp only [Result.toState_pc, sMissZ.res, E.eval]; rfl
  · simp only [Result.toState_getReg, sMissZ.res]; rfl
  · simp only [Result.toState_getReg, sMissZ.res]; rfl

theorem accept_lower (j : CodeAt im 0x3480 [0xdfdfe06f#32]) (d : CodeAt im 0x227c acceptCode)
    (pc : s.pc = 0x3480) (lt : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x233c ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,q1,p1,r1,m1⟩ := jump1 (q := 0x227c#64) sAccJ rfl rfl
    (fun s => by simp only [Result.toState_pc, sAccJ.res, E.eval]) rfl rfl
    (fun s => trivial) j pc
  have q2 := symRun_sound sAccT (CodeAt.sub d 0 2 (by decide)) u p1 trivial
  have p2 : (sAccT.res.toState u).pc = 0x233c#64 := by
    have h : (u.getReg .x2).ult 0xfa0000#64 = true := by rw [r1 .x2 (by decide)]; exact lt
    simp only [Result.toState_pc, sAccT.res, E.eval, CmpOp.eval, h, if_true]
  exact ⟨_, q1.trans q2, p2, r1.trans (SymState.regsPreserved (clob := [.x6]) rfl u _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩

theorem accept_top (j : CodeAt im 0x3480 [0xdfdfe06f#32]) (d : CodeAt im 0x227c acceptCode)
    (pc : s.pc = 0x3480) (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x3488 ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,q1,p1,r1,m1⟩ := jump1 (q := 0x227c#64) sAccJ rfl rfl
    (fun s => by simp only [Result.toState_pc, sAccJ.res, E.eval]) rfl rfl
    (fun s => trivial) j pc
  have q2 := symRun_sound sAccT (CodeAt.sub d 0 2 (by decide)) u p1 trivial
  have p2 : (sAccT.res.toState u).pc = 0x2284#64 := by
    have h : (u.getReg .x2).ult 0xfa0000#64 = false := by rw [r1 .x2 (by decide), sp]; decide
    simp only [Result.toState_pc, sAccT.res, E.eval, CmpOp.eval, h, Bool.false_eq_true, if_false]
  have r2 : RegsPreserved [.x6] u (sAccT.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (sAccT.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize sAccT.res.toState u = v at *
  have q3 := symRun_sound sAccZ (CodeAt.sub d 2 1 (by decide)) v p2 trivial
  exact ⟨_, (q1.trans q2).trans q3, by simp only [Result.toState_pc, sAccZ.res, E.eval]; rfl,
    (r1.trans r2 (c := [.x6]) (by decide) (by decide)).trans (SymState.regsPreserved (clob := []) rfl v _)
      (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl v _ a).trans ((m2 a).trans (m1 a))⟩


theorem Linked.walk (hc : Linked im) : CodeAt im walkPC walkCode := CodeAt.sub hc.shared 0 105 (by decide)
theorem Linked.missJ (hc : Linked im) : CodeAt im 0x3478 [0xdf1fe06f#32] :=
  CodeAt.sub hc.shared 144 1 (by decide)
theorem Linked.acceptJ (hc : Linked im) : CodeAt im 0x3480 [0xdfdfe06f#32] :=
  CodeAt.sub hc.shared 146 1 (by decide)
theorem Linked.tramp (hc : Linked im) : CodeAt im restPC [0x2ec0106f#32] := CodeAt.sub hc.hole 0 1 (by decide)
theorem Linked.chains (hc : Linked im) : CodeAt im 0x20f8 chainsWords := CodeAt.sub hc.hole 1 92 (by decide)
theorem Linked.miss (hc : Linked im) : CodeAt im 0x2268 missCode := CodeAt.sub hc.hole 93 5 (by decide)
theorem Linked.accept (hc : Linked im) : CodeAt im 0x227c acceptCode := CodeAt.sub hc.hole 98 3 (by decide)

theorem jump {p : Word} {w : BitVec 32} (code : CodeAt im p [w]) (d : BitVec 21)
    (dec : decodeInstruction w = some (.base (.JAL .x0 d))) (pc : s.pc = p) :
    Steps im s 1 1 (s.setPC (p + signExtend21 d)) := by
  have run := Steps.of_j ((CodeAt.fetch_at code 0 w rfl s (pc.trans (BitVec.add_zero p).symm)).trans dec)
  rwa [pc] at run

theorem Linked.tail (hc : Linked im) : WalkTail im walkPC stubPC :=
  ⟨CodeAt.sub hc.shared 106 38 (by decide),CodeAt.sub hc.stub 0 3 (by decide),fun s hp => by
    have r := jump (CodeAt.sub hc.shared 105 1 (by decide)) 0x664#21 rfl hp
    rwa [show walkPC + BitVec.ofNat 64 (4*105) + signExtend21 0x664#21 = stubPC from by decide] at r⟩

theorem Linked.entry (hc : Linked im) : WalkEntry im walkPC stubPC (stubPC+12) :=
  ⟨hc.tail,CodeAt.sub hc.stub 3 1 (by decide),fun s hp => by
    have r := jump (CodeAt.sub hc.stub 4 1 (by decide)) 0x1ff990#21 rfl
      (hp.trans (by rw [BitVec.add_assoc]; rfl))
    rwa [show stubPC + BitVec.ofNat 64 (4*4) + signExtend21 0x1ff990#21 = walkPC+424 from by decide] at r⟩

theorem enter (hc : Linked im) (pc : s.pc = restPC+584) :
    Steps im s 1 1 ((s.setReg .x3 pickPC).setPC rootPC) := by
  have hf : fetch im s = some (.base (.JAL .x3 0x1ffba0)) :=
    (CodeAt.fetch_at hc.start 0 _ rfl s (by simpa using pc)).trans rfl
  have hs : ordinaryStep s (.base (.JAL .x3 0x1ffba0)) =
      some ((s.setReg .x3 pickPC).setPC rootPC) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem return3 {p dst : Word} {op : BitVec 32} (code : CodeAt im p [op]) (d : BitVec 12)
    (dec : decodeInstruction op = some (.base (.JALR .x0 .x3 d))) (pc : s.pc = p)
    (target : (s.getReg .x3 + signExtend12 d) &&& ~~~1#64 = dst) :
    Steps im s 1 1 (s.setPC dst) := by
  have hf := (CodeAt.fetch_at code 0 op rfl s (by simpa using pc)).trans dec
  have hs : ordinaryStep s (.base (.JALR .x0 .x3 d)) = some (s.setPC dst) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg]
    exact congrArg s.setPC target
  exact Steps.step hf hs (Steps.refl _)

theorem resume_run (hc : Linked im) (pc : s.pc = u1P 44) (link : s.getReg .x3 = pickPC) :
    Steps im s 1 1 (s.setPC restPC) :=
  return3 hc.again 0xdb4 rfl pc (by rw [link]; rfl)

theorem miss_exit (hc : Linked im) (pc : s.pc = failPC) :
    Steps im s 2 2 (s.setPC ((s.getReg .x3 + signExtend12 0xff4) &&& ~~~1#64)) :=
  ((hc.jumps s).2 pc).trans (return3 hc.lost 0xff4 rfl rfl rfl)

theorem win_exit (hc : Linked im) (pc : s.pc = hitPC) :
    Steps im s 2 2 (s.setPC ((s.getReg .x3 + signExtend12 0) &&& ~~~1#64)) :=
  ((hc.jumps s).1 pc).trans (return3 hc.won 0 rfl rfl rfl)

shrincs_block zeroBlock := symRun {} [0x00000513#32] stopPC 1

theorem exhausted (hc : Linked im) (pc : s.pc = restPC+576) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound zeroBlock hc.stop s pc trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem fail_run (hc : Linked im) (pc : s.pc = failPC) (link : s.getReg .x3 = pickPC) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := miss_exit hc pc
  rw [link] at a
  obtain ⟨t,c,p,z,g,m⟩ := exhausted hc (s := s.setPC stopPC) rfl
  exact ⟨_,a.trans c,p,z,g,m⟩

abbrev hitClob := [Reg.x5,.x6,.x7,.x24,.x25,.x28]
shrincs_block indices := symRun {} (hitCode.take 8) pickPC 8
shrincs_block exchange := symRun {} ((hitCode.drop 8).take 3) (pickPC+32) 3
shrincs_block oneBased := symRun {} (hitCode.drop 11) (pickPC+44) 2

private theorem index_eq {p b : Word} {B y : Nat} (base : b + 24#64 = BitVec.ofNat 64 B)
    (ptr : p = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536) :
    (p-b) / 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 y := by
  have h : p-b = BitVec.ofNat 64 (24*(y+1)) := by
    rw [ptr,BitVec.ofNat_add,← base,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
    rw [BitVec.add_assoc,BitVec.add_comm (24#64),BitVec.add_comm b,BitVec.add_sub_cancel]
  have div : (p-b) / 24#64 = BitVec.ofNat 64 (y+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [h,BitVec.toNat_udiv,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega : y+1 < 2^64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 24)
  rw [div,ofN_dec]

theorem hit_run (hc : Linked im) (pc : s.pc = hitPC) (link : s.getReg .x3 = pickPC) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 15 ∧ Steps im s n (n+3) t ∧ t.pc = twinPC ∧
      t.getReg .x24 = BitVec.ofNat 64 ((prU st e y).1+1) ∧
      t.getReg .x25 = BitVec.ofNat 64 ((prU st e y).2+1) ∧
      RegsPreserved hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : Steps im s 2 2 (s.setPC pickPC) := by
    have run := win_exit hc pc
    rw [link] at run
    exact run
  have c := CodeAt.sub hc.hit 0 8 (by decide)
  rw [List.drop_zero] at c
  have ubase' : (s.setPC pickPC).getReg .x27 = BitVec.ofNat 64 UB := ubase
  have run : Steps im s 10 13 (indices.res.toState (s.setPC pickPC)) :=
    pre.trans (symRun_sound indices c (s.setPC pickPC) rfl (by
      simp only [Result.obligs,indices.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ubase']
      decide))
  let u := indices.res.toState (s.setPC pickPC)
  have ys : u.getReg .x5 = BitVec.ofNat 64 y := index_eq base ptr hy
  have es : u.getReg .x6 = BitVec.ofNat 64 e := by
    change s.getMem (s.getReg .x27+128#64) = _
    rw [ubase]; exact fixed
  have side : u.pc = if st%2 = 1 then pickPC+44 else pickPC+32 := by
    simp only [u,Result.toState_pc,indices.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if s.getMem (s.getReg .x27+136#64) = s.getReg .x27+32#64 then _ else _) = _
    rw [ubase]
    change (if ub s 136 = _ then _ else _) = _
    rw [dest]
    unfold ptU
    split <;> decide
  have g : RegsPreserved hitClob s u := SymState.regsPreserved rfl (s.setPC pickPC) _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl (s.setPC pickPC) _
  have endCode : CodeAt im (pickPC+44) (hitCode.drop 11) := CodeAt.sub hc.hit 11 2 (by decide)
  change Steps im s 10 13 u at run
  generalize u = v at ys es side g mem run
  by_cases odd : st%2 = 1
  · rw [if_pos odd] at side
    have finish := symRun_sound oneBased endCode v side trivial
    refine ⟨_,12,by decide,run.trans finish,rfl,?_,?_,g.trans
      (SymState.regsPreserved (clob := hitClob) rfl v _) (by decide) (by decide),fun a => mem a⟩
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_pos odd,BitVec.ofNat_add]
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_pos odd,BitVec.ofNat_add]
  · rw [if_neg odd] at side
    have swap := symRun_sound exchange (CodeAt.sub hc.hit 8 3 (by decide)) v side trivial
    have finish := symRun_sound oneBased endCode _ (show (exchange.res.toState v).pc = pickPC+44 from rfl) trivial
    have g' : RegsPreserved hitClob v (exchange.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_,15,le_rfl,(run.trans swap).trans finish,rfl,?_,?_,(g.trans (c := hitClob) g' (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := hitClob) rfl _ _) (by decide) (by decide),fun a => mem a⟩
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_neg odd,BitVec.ofNat_add]
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_neg odd,BitVec.ofNat_add]


abbrev ResultP := Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)
def changed := Reg.x3 :: Reg.x24 :: rootClob

def After (U : Up) (F n j : Nat) (h : HalfP) (s t : MachineState) (r : ResultP) (κ m : Nat) : Prop :=
  RegsPreserved changed s t ∧ MemEqOutside (rootRange F) s t ∧ m ≤ n ∧
  match r with
  | .inr (n',j') =>
    t.pc = restPC ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) ∧
    t.getReg .x23 = 135 ∧ t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0 ∧
    ub t 112 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧
    1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧ κ ≤ 45 + 58*m + 13800*(j-j')
  | .inl none => t.pc = outPC ∧ t.getReg .x10 = 0 ∧ κ ≤ 41 + 58*m + 13800*(j+1)
  | .inl (some (p,a)) =>
    t.pc = twinPC ∧ κ ≤ 56 + 58*m + 13800*(j+1) ∧ p ∈ h.q ∧
    t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
    ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem finish (hc : Linked im) {U : Up} {F B n j κ m : Nat} {h : HalfP}
    {t : MachineState} {r : ResultP} (post : RootPost U F B n j h ((s.setReg .x3 pickPC).setPC rootPC) t r κ m)
    (bounds : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length)
    (left : h.l.es.length < 65536) (right : h.r.es.length < 65536) :
    ∃ v a b, Steps im t a b v ∧ a ≤ b ∧ b ≤ 18 ∧ After U F n j h s v r (1+κ+b) m := by
  obtain ⟨regs,mem,le,H⟩ := post
  have link : t.getReg .x3 = pickPC := regs .x3 (by decide)
  have old : RegsPreserved changed s t := by
    intro r hr
    refine (regs r ?_).trans ?_
    · exact fun h => hr (by simp [changed,h])
    · cases r <;> first | rfl | exact False.elim (hr (by decide))
  rcases r with (_|⟨p,z⟩)|⟨n',j'⟩
  · obtain ⟨v,run,pc,r10,gr,mr⟩ := fail_run hc H.1 link
    exact ⟨_,_,_,run,le_rfl,by decide,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pc,r10,by have := H.2; omega⟩
  · obtain ⟨pc,bill,hp,base,ubase,dest,⟨e,y,eq,fixed,ptr⟩,ds,dec,ok,digs⟩ := H
    have hy : y < 65536 := by
      have valid := bounds p hp
      rw [eq,prU] at valid
      split at valid <;> simp only at valid <;> omega
    obtain ⟨v,a,ha,run,pv,vl,vr,gr,mr⟩ := hit_run hc pc link base ptr hy ubase fixed dest
    exact ⟨_,_,_,run,by omega,by omega,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pv,by omega,hp,by rw [eq]; exact vl,
      by rw [eq]; exact vr,ds,dec,ok,fun i hi => (mr _).trans (digs i hi)⟩
  · obtain ⟨pc,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,bill⟩ := H
    exact ⟨_,_,_,resume_run hc pc link,le_rfl,by decide,old,mem,le,
      rfl,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,by omega⟩


structure Popped (d : Plan) (U : Up) (F n j : Nat) (h : HalfP) (s : MachineState) : Prop where
  pc : s.pc = restPC+584
  source : ∃ u p q, Cursor d u 1 h.s h.q ∧ MemEqOutside (takeRange 1) u s ∧
    h.q = p::q ∧ s.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ s.getReg .x25 = BitVec.ofNat 64 (p.2+1)
  bounds : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length
  row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1)
  left : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 2+8))) 0).toNat = d.entry 2
  right : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 3+8))) 0).toNat = d.entry 3
  sl : RootSlab s (d.entry 2) h.l
  sr : RootSlab s (d.entry 3) h.r
  fix : OfferFix U s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  offers : ub s 112 = BitVec.ofNat 64 n
  budget : ub s 120 = BitVec.ofNat 64 j

set_option maxRecDepth 8000 in
theorem queue_run (hc : Linked im) {d : Plan} {U : Up} {F n j k : Nat} {h : HalfP} {c : Ctx}
    (a : Popped d U F n j h s) (up : UpOK U) (fa : F%8 = 0) (fl : MS_TAB_END+48 ≤ F)
    (fh : F+144 ≤ Survive.RO_FOLD_ODD)
    (ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)
      (62 + 58*h.q.length + 13800*(j+1)) (After U F n j h s) := by
  obtain ⟨u,p,q,cur,mem,pq,xl,xr⟩ := a.source
  have main := packed_offers hc.offers (s := (s.setReg .x3 pickPC).setPC rootPC) rfl cur mem pq a.bounds a.row xl xr
    a.left a.right
    ⟨a.sl.align,a.sl.low,a.sl.high,a.sl.short,a.sl.values⟩
    ⟨a.sr.align,a.sr.low,a.sr.high,a.sr.short,a.sr.values⟩
    up (a.fix.placed (fun _ _ => rfl)) a.sp fa fl fh a.offers a.budget ask nz hn hj
  rw [← bind_pure (offP ..)]
  refine (Amt.steps (Q := After U F n j h s) (k1 := 1)
    (K := 61 + 58*h.q.length + 13800*(j+1)) (enter hc a.pc) le_rfl le_rfl
    (Amt.bind main (by clear * - j h; omega) ?_)).mono (by clear * - j h; omega) (fun _ _ _ _ _ h => h)
  intro t r κ m bound post
  obtain ⟨v,x,y,run,xy,le,hv⟩ := finish (s := s) hc post a.bounds a.sl.short a.sr.short
  refine (Amt.steps (k1 := y) (K := 0) run xy le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [Nat.add_zero,Nat.add_zero,← Nat.add_assoc]
  exact ⟨hv.1,hv.2.1,hv.2.2⟩


set_option maxRecDepth 8000

theorem next_below (c : Ctx) (K y tr lf : Nat) (l : Tr) {k : Nat} (x : Nat) (lt : k < K) :
    nextP (upCtx c K y tr lf) l k x = nextP c l k x := by
  induction l generalizing k x with
  | tip n =>
    funext a
    cases a <;> simp only [nextP,tipP,upCtx,if_neg lt.ne]
  | join m n l r hl hr =>
    funext a
    cases a with
    | tip => rfl
    | join es a b st q =>
      rw [nextP,nextP,hl _ (by omega),hr _ (by omega)]
      simp only [askP,upCtx,if_neg lt.ne]

structure Job where
  d : WalkPlan
  U : Up
  ends : List (List Node)
  F : Nat
  m : Nat
  n : Nat
  l : Tr
  r : Tr

namespace Job
variable {J : Job} {s t u : MachineState} {n j : Nat} {h : HalfP} {im : Image}

def k (J : Job) := htHeight J.d.layer
def ctx (J : Job) := upCtx (htCtx J.d.layer J.d.tree J.ends) J.k J.U.y J.U.tree J.U.lf
def judge (J : Job) := accU (skipOK J.U.y) J.U.y J.U.cr
def writes (J : Job) := [(0x1000,0x1060),(0x40000,J.d.rowEnd),(0x700000,J.d.limit)] ++
  rootRange J.F

structure Valid (J : Job) : Prop where
  plan : J.d.Valid
  eq : htShape J.d.layer = .join J.m J.n J.l J.r
  up : UpOK J.U
  align : J.F%8 = 0
  low : MS_TAB_END+48 ≤ J.F
  high : J.F+144 ≤ 0xfa0000

theorem Valid.below (v : J.Valid) {t : MachineState} (sp : t.getReg .x2 = BitVec.ofNat 64 J.F) :
    (t.getReg .x2).ult 0xfa0000#64 = true := by
  have := v.high
  rw [sp]
  simp only [BitVec.ult,BitVec.toNat_ofNat,decide_eq_true_eq]
  omega

theorem Valid.loc (v : J.Valid) : Located J.d.layer (.join J.m J.n J.l J.r) 1 J.k 0 := by
  refine ⟨(by decide : ∀ l < 4, htHeight l ≤ 10) _ J.d.layer.isLt,by decide,0,v.eq.symm⟩

theorem Valid.rows (v : J.Valid) (hd : J.d.Descriptors s J.ends) :
    Rows J.d s J.ends (.join J.m J.n J.l J.r) 1 J.k 0 := v.eq ▸ hd.1

abbrev Live (J : Job) (s : MachineState) (h : HalfP) :=
  Filling J.d J.m J.n J.l J.r 1 [] s h

structure State (J : Job) (s : MachineState) (n j : Nat) : Prop where
  desc : J.d.Descriptors s J.ends
  fix : OfferFix J.U s
  sp : s.getReg .x2 = BitVec.ofNat 64 J.F
  offers : ub s 112 = BitVec.ofNat 64 n
  skips : ub s 120 = BitVec.ofNat 64 j
  tree : s.getMem 0x1008 = BitVec.ofNat 64 J.d.tree
  table : s.getReg .x18 = 0x40000
  packet : s.getReg .x22 = 0x1000
  radix : s.getReg .x23 = 135

theorem State.relink (a : J.State s n j) (mm : ∀ p, t.getMem p = s.getMem p)
    (rr : RegsPreserved [.x20] s t) : J.State t n j := by
  have read (z : Nat) : ub t z = ub s z := mm _
  have g := a.fix
  have rf : RowFrame J.d s t := ⟨fun _ _ _ _ _ => mm _,fun _ _ _ => mm _⟩
  refine ⟨rf.descriptors a.desc,⟨(read _).trans g.hd,(read _).trans g.tree,
    (read _).trans g.z6,(read _).trans g.z7,(read _).trans g.cr,(read _).trans g.m,g.addr,?_⟩,
    (rr _ (by decide)).trans a.sp,(read _).trans a.offers,
    (read _).trans a.skips,(mm _).trans a.tree,(rr _ (by decide)).trans a.table,
    (rr _ (by decide)).trans a.packet,(rr _ (by decide)).trans a.radix⟩
  exact ro_frame (rs := []) g.ro (fun p _ => mm p) (by simp)

theorem State.walk (a : J.State s n j) (f : Fixed J.d s t) : J.State t n j := by
  have bounds := J.d.bounds
  have read (z : Nat) (le : z ≤ 120) : ub t z = ub s z := by
    apply f.mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g := a.fix
  refine ⟨f.descriptors a.desc,⟨(read _ (by decide)).trans g.hd,(read _ (by decide)).trans g.tree,
    (read _ (by decide)).trans g.z6,(read _ (by decide)).trans g.z7,
    (read _ (by decide)).trans g.cr,(read _ (by decide)).trans g.m,g.addr,?_⟩,
    (f.regs _ (by decide)).trans a.sp,(read _ (by decide)).trans a.offers,
    (read _ (by decide)).trans a.skips,f.tree.trans a.tree,(f.regs _ (by decide)).trans a.table,
    (f.regs _ (by decide)).trans a.packet,(f.regs _ (by decide)).trans a.radix⟩
  apply ro_frame g.ro f.mem
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Survive.RO_FOLD_ODD
  omega

theorem Valid.read (v : J.Valid) (mem : MemEqOutside (rootRange J.F) s t)
    (b : Nat) (lo : 0x40000 ≤ b) (hi : b < 0xdad2a0)
    (out : b < stateAddr 1+32 ∨ stateAddr 1+40 ≤ b) :
    t.getMem (BitVec.ofNat 64 b) = s.getMem (BitVec.ofNat 64 b) := by
  have := v.low
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [UB,rootRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold MS_TAB_END at *
  omega

theorem Valid.frame (v : J.Valid) (mem : MemEqOutside (rootRange J.F) s t) :
    RowFrame J.d s t := by
  have bounds := J.d.bounds
  refine ⟨fun i hi off ho k => v.read mem _ ?_ ?_ ?_,fun z l h => v.read mem _ (by omega)
    (by omega) (by unfold stateAddr; omega)⟩ <;> unfold stateAddr <;> omega

theorem State.again (a : J.State s n j) (v : J.Valid)
    (reg : RegsPreserved changed s t) (mem : MemEqOutside (rootRange J.F) s t)
    (r : t.getReg .x23 = 135) {n' j' : Nat}
    (b : ub t 112 = BitVec.ofNat 64 n') (c : ub t 120 = BitVec.ofNat 64 j') :
    J.State t n' j' := by
  have lo : 0xdd3000+48 ≤ J.F := v.low
  have read (z : Nat) (le : z < 16 ∨ 48 ≤ z ∧ z < 64 ∨ 96 ≤ z ∧ z < 112) :
      ub t z = ub s z := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g := a.fix
  refine ⟨(v.frame mem).descriptors a.desc,⟨(read _ (by decide)).trans g.hd,
    (read _ (by decide)).trans g.tree,(read _ (by decide)).trans g.z6,(read _ (by decide)).trans g.z7,
    (read _ (by decide)).trans g.cr,(read _ (by decide)).trans g.m,g.addr,?_⟩,
    (reg _ (by decide)).trans a.sp,b,c,(mem _ ?_).trans a.tree,(reg _ (by decide)).trans a.table,
    (reg _ (by decide)).trans a.packet,r⟩
  · apply ro_frame g.ro mem
    have := v.high
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    unfold Survive.RO_FOLD_ODD
    omega
  · simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [show (0x1008 : Word).toNat = 4104 from rfl]
    omega

theorem Live.again (a : J.Live s h) (v : J.Valid) (hd : J.d.Descriptors s J.ends)
    (mem : MemEqOutside (rootRange J.F) s t)
    (empty : t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0) :
    J.Live t {h with q := []} := by
  have cur : Cursor J.d t 1 h.s [] :=
    ⟨by rw [v.read mem _ (by decide) (by decide) (by decide),a.tree.2.2.1.1],
      [],by rw [empty]; rfl,True.intro,rfl⟩
  exact ⟨(a.tree.replaceQueue v.plan (v.rows hd) a.even a.refs (fun _ => rfl) (v.read mem) cur).2,
    a.even,⟨by simp,a.refs.2⟩⟩

theorem chain_eq {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L M : List Nat}, Chain f s eb L → Chain f s eb M → hd1 L = hd1 M → L = M
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [hd1] at h
  | _ :: _, [], _, _, h => by simp [hd1] at h
  | x :: L, y :: M, a, b, h => by
    obtain rfl : x = y := by simpa [hd1] using h
    rw [chain_eq a.2 b.2 (a.1.symm.trans b.1)]

theorem chain_suf {f : Nat} {s : MachineState} {eb : Nat} : ∀ (A : List Nat) {B : List Nat}, Chain f s eb (A ++ B) → Chain f s eb B
  | [], _, h => h
  | _ :: A, _, h => chain_suf A h.2

theorem chain_nodup {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L : List Nat}, Chain f s eb L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    refine List.nodup_cons.2 ⟨fun hx => ?_, chain_nodup h.2⟩
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    have h2 : Chain f s eb (x :: B) := chain_suf A (e ▸ h.2)
    have := congrArg List.length (chain_eq h h2 rfl)
    rw [e] at this; simp at this; omega

theorem Live.length (a : J.Live s h) : h.q.length ≤ max J.l.cap J.r.cap := by
  obtain ⟨_,xs,_,ch,eq⟩ := a.tree.2.2.1
  unfold partners at eq
  have sub : xs ⊆ List.range (max J.l.cap J.r.cap) := by
    intro x hx
    have e := a.refs.1
    rw [eq] at e
    have z := e _ (List.mem_map_of_mem hx)
    have l := Z.Even.capZ a.even.2.2.2.1
    have r := Z.Even.capZ a.even.2.2.2.2
    rw [List.mem_range]
    split at z <;> simp only at z <;> omega
  rw [eq,List.length_map]
  simpa using (List.subperm_of_subset (chain_nodup ch) sub).length_le

theorem Valid.slab (v : J.Valid) {i k x : Nat} {b : PSt} {l : Tr}
    (lo : 2 ≤ i) (hi : i < 2*J.d.width) (rows : Rows J.d s J.ends l i k x)
    (a : Packed.TreeAt J.d s l i b) (e : Even l b) : RootSlab s (J.d.entry i) b := by
  obtain ⟨_,le,tip,sl⟩ := a.saved rows e
  obtain ⟨al,low,_,cap,_⟩ := v.plan.1 i lo hi
  have lim := WalkPlan.entry_room v.plan lo hi
  have bounds := J.d.bounds
  have endB := (WalkPlan.bucket_room v.plan (i := 1) le_rfl (by omega)).2
  exact RootSlab.of_saved sl al low (by unfold MS_TAB_END; omega) (by omega)

theorem dequeue (hc : Linked im) (v : J.Valid) (a : J.State s n j) (live : J.Live s h)
    (hp : s.pc = walkPC+160) (here : Here s 1) (head : (s.getReg .x6).toNat = headAt s 1)
    (ne : h.q ≠ []) :
    ∃ t z, z ≤ 41 ∧ Steps im s z z t ∧ Fixed J.d s t ∧
      J.Live t {h with q := h.q.tail} ∧ Popped J.d J.U J.F n j h t := by
  obtain ⟨l,r,st,qs⟩ := h
  cases qs with
  | nil => exact absurd rfl ne
  | cons p q =>
    have rows := v.rows a.desc
    obtain ⟨t0,z,hz,run0,pt0,xl0,xr0,reg0,mem0,cur0,_⟩ :=
      take_run hc.walk s hp v.plan a.desc rows live.tree live.even
        (live.refs.1 p List.mem_cons_self) v.loc.1 (by decide) here a.packet a.tree head
    obtain ⟨t,run1,pt,r6,m6⟩ := accept_lower hc.acceptJ hc.accept (by rw [pt0]; rfl)
      (v.below ((reg0 .x2 (by decide)).trans a.sp))
    have run : Steps im s (z+3) (z+3) t := run0.trans run1
    have xl : t.getReg .x24 = BitVec.ofNat 64 (p.1+1) := (r6 .x24 (by decide)).trans xl0
    have xr : t.getReg .x25 = BitVec.ofNat 64 (p.2+1) := (r6 .x25 (by decide)).trans xr0
    have reg : RegsPreserved askClob s t := reg0.trans r6 (by decide) (by decide)
    have mem : MemEqOutside (takeRange 1) s t := fun b hb => (m6 b).trans (mem0 b hb)
    have cur := cur0.same m6
    have out : MemEqOutside (joinRange 1) s t := by
      intro b hb
      apply mem
      simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hb ⊢
      omega
    have bounds := J.d.bounds
    have fixed := ask_fixed (d := J.d) (i := 1) (by omega) reg out
    have next := (live.tree.take v.plan rows live.even live.refs (fun _ => rfl) out cur).2
    have b := a.walk fixed
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows b.desc
    refine ⟨t,z+3,by omega,run,fixed,⟨next,live.even,⟨fun y hy => live.refs.1 y
      (List.mem_cons_of_mem _ hy),live.refs.2⟩⟩,by rw [pt]; rfl,
      ⟨s,p,q,live.tree.2.2.1,mem,rfl,xl,xr⟩,live.refs.1,(reg _ (by decide)).trans here.row,
      (b.desc.2 2 le_rfl (by omega)).2,(b.desc.2 3 (by decide) (by omega)).2,
      v.slab le_rfl (by omega) rl next.2.2.2.2.1 live.even.2.2.2.1,
      v.slab (by decide) (by omega) rr next.2.2.2.2.2 live.even.2.2.2.2,
      b.fix,b.sp,b.offers,b.skips⟩

abbrev space (J : Job) := Z.most J.l + Z.most J.r
abbrev used (h : HalfP) := Z.have' h.l + Z.have' h.r

theorem Live.budget (a : J.Live s h) :
    used h ≤ J.space ∧ h.s ≤ J.l.cap+J.r.cap := by
  have ⟨_,ll,lr,el,er⟩ := a.even
  have := Z.Even.capZ el
  have := Z.Even.capZ er
  exact ⟨Nat.add_le_add (Z.Even.mostZ el) (Z.Even.mostZ er),by omega⟩

theorem fill (hc : Linked im) (v : J.Valid) (a : J.State s n j) (live : J.Live s h)
    (hp : s.pc = walkPC) (here : Here s 1) (link : s.getReg .x20 = walkPC+428) (empty : h.q = []) :
    Amt im s (fillP J.m (nextP J.ctx J.l (J.k-1) 0) (nextP J.ctx J.r (J.k-1) 1)
      (J.l.cap+J.r.cap) h) (192*(J.space-used h)+300) fun t y cost calls =>
      FillPost walkPC J.d J.m J.n J.l J.r 1 [] s h t y cost calls ∧
      (y.2.q ≠ [] → h.s < y.2.s) := by
  obtain ⟨pos,_,ll,rr⟩ := v.loc.join
  have fl := fill_ok (i := 1) hc.walk hc.tail v.plan (next_ok hc.walk hc.tail v.plan (by decide) ll)
    (next_ok hc.walk hc.tail v.plan (by decide) rr)
    s [] h (J.l.cap+J.r.cap) (by omega) (fun _ => rfl) a.desc (v.rows a.desc)
    hp here a.packet a.radix link a.tree live
  have fk := v.loc.failure
  have := v.loc.1
  rw [Z.fz] at fk
  unfold ctx
  rw [next_below _ _ _ _ _ J.l _ (by omega),next_below _ _ _ _ _ J.r _ (by omega)]
  have g := SimRun.inv fl (fill_advance _ h)
  refine g.conseq (by unfold space used; omega) ?_
  rintro t y c ⟨⟨b,hb,hs,hc,post⟩,adv⟩ _
  exact ⟨b,by unfold space used; omega,hs,hc,post,adv.2 empty⟩

abbrev Answer := Option ((VT × VT) × BitVec 256)

def Hit (J : Job) (t : MachineState) (y : Answer) :=
  t.pc = twinPC ∧ J.d.Descriptors t J.ends ∧
  ∃ (l r : PSt) (p : Nat × Nat) (a : BitVec 256),
    Packed.TreeAt J.d t J.l 2 l ∧ Packed.TreeAt J.d t J.r 3 r ∧
    Even J.l l ∧ Even J.r r ∧ Indexed l ∧ Indexed r ∧
    p.1 < l.es.length ∧ p.2 < r.es.length ∧
    t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
    (∃ ds, decodeHWotsTarget J.U.y J.U.cr a = some ds ∧ skipOK J.U.y ds = true ∧
      WDigs t ds (htL J.U.y)) ∧
    y = (if l.twins || r.twins then none else some ((l.pick p.1,r.pick p.2),a))

def Exit (J : Job) (t : MachineState) (y : Answer) :=
  t.getReg .x2 = BitVec.ofNat 64 J.F ∧
    ((t.pc = outPC ∧ t.getReg .x10 = 0 ∧ y = none) ∨ J.Hit t y)

theorem wrWalk (f : Fixed J.d s t) : MemEqOutside J.writes s t :=
  fun p hp => f.mem p (fun r hr => hp r (List.mem_append_left _ hr))

theorem wrQueue (mem : MemEqOutside (rootRange J.F) s t) : MemEqOutside J.writes s t :=
  fun p hp => mem p (fun r hr => hp r (List.mem_append_right _ hr))

def price (J : Job) (f n j : Nat) (h : HalfP) :=
  192*(J.space-used h) + 90*f + 58*n + 13800*(j+1) + 58*max J.l.cap J.r.cap + 300

def Post (J : Job) (s : MachineState) (n : Nat) (h : HalfP)
    (t : MachineState) (y : Answer) (_cost calls : Nat) :=
  MemEqOutside J.writes s t ∧ J.Exit t y ∧ calls + used h ≤ J.space+n

theorem try_run (hc : Linked im) (v : J.Valid) (f : Nat)
    (a : J.State s n j) (live : J.Live s h) (hp : s.pc = restPC) (here : Here s 1)
    (empty : h.q = []) (nz : 1 ≤ n) (hn : n < 2^32) (hj : j < 2^32)
    (fuel : J.l.cap + J.r.cap < f+h.s) :
    Amt im s (tryP J.ctx J.judge J.m J.l J.r J.k f n j h) (J.price f n j h)
      (J.Post s n h) := by
  induction f generalizing s n j h with
  | zero => have := live.budget; omega
  | succ f ih =>
    let s' := ((s.setPC (walkPC+424)).setReg .x20 (walkPC+428)).setPC walkPC
    have go : Steps im s 2 2 s' := by
      have r := jump hc.tramp 0x12ec#21 rfl hp
      rw [show restPC + signExtend21 0x12ec#21 = walkPC+424 from by decide] at r
      exact r.trans (entry_step hc.tail _ rfl)
    rw [tryP]
    refine (Amt.steps (k1 := 2) (K := J.price (f+1) n j h - 2) go le_rfl le_rfl ?_).mono
      (by unfold price; omega) (fun _ _ _ _ _ g => g)
    unfold price
    have mm : ∀ p, s'.getMem p = s.getMem p := fun _ => rfl
    have rr : RegsPreserved [.x20] s s' := fun r hr => by
      have ne : Reg.x20 ≠ r := fun e => hr (by simp [e])
      simp only [s',MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ ne
    have a' : J.State s' n j := a.relink mm rr
    refine Amt.bind (fill hc v a' (live.same v.plan (v.rows a.desc) mm) rfl
      (here.keep rr (by decide)) (by simp [s',MachineState.getReg_setPC,MachineState.getReg_setReg_eq])
      empty) (by omega) ?_
    rintro u ⟨ok,b⟩ fee calls le ⟨⟨fix,_,bLive,num,res⟩,adv⟩
    dsimp only at bLive num res adv ⊢
    have read : J.Live u b := bLive
    have next := a'.walk fix
    have remaining := read.budget.1
    have total : calls + used h = used b := by unfold used; omega
    have wr : MemEqOutside J.writes s u := fun p hp => (wrWalk (J := J) fix p hp).trans (mm p)
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false,restUP] at res ⊢
      obtain ⟨_,pu,_⟩ := res
      obtain ⟨t1,run1,pt1,r25,m25⟩ := miss_lower hc.missJ hc.miss (by rw [pu]; rfl) (v.below next.sp)
      obtain ⟨t,run,pt,fail,reg,mem⟩ := exhausted hc (s := t1) (by rw [pt1]; rfl)
      refine (Amt.steps (k1 := 4) (K := 0) (run1.trans run) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold space at *; omega) (fun _ _ _ _ _ g => g)
      exact ⟨fun p h => (mem p).trans ((m25 p).trans (wr p h)),
        ⟨((reg _ (by decide)).trans (r25 _ (by decide))).trans next.sp,Or.inl ⟨pt,fail,rfl⟩⟩,by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨bill,pu,ne,hu,head⟩ := res
      have step := adv ne
      have size := Live.length read
      obtain ⟨w,z,hz,pop,fx,tail,popped⟩ := dequeue hc v next read pu hu head ne
      have sw := next.walk fx
      have ww := wr.trans (wrWalk (J := J) fx)
      have off := queue_run (c := J.ctx) (k := J.k) hc popped v.up v.align v.low (v.high.trans (by decide))
        (by intro l r; simp [ctx,upCtx]) nz hn hj
      refine (Amt.steps (k1 := z) (K := J.price (f+1) n j h - 2 - fee - z) pop le_rfl le_rfl ?_).mono
        (by unfold price; omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind off (by unfold price; omega) ?_
      rintro t y cost m bound ⟨reg,mem,ml,result⟩
      have wt := ww.trans (wrQueue (J := J) mem)
      have sp := (reg .x2 (by decide)).trans sw.sp
      rcases y with (_|⟨p,ans⟩)|⟨n',j'⟩
      · exact Amt.pure ⟨wt,⟨sp,Or.inl ⟨result.1,result.2.1,rfl⟩⟩,by omega⟩
      · obtain ⟨pc,_,inQ,xl,xr,digs⟩ := result
        have ref := read.refs.1 p inQ
        obtain ⟨_,_,_,_,tl,tr⟩ := tail.tree.reframe v.plan (v.rows sw.desc)
          tail.even tail.refs (fun _ => rfl) (v.read mem)
        exact Amt.pure ⟨wt,⟨sp,Or.inr ⟨pc,(v.frame mem).descriptors sw.desc,b.l,b.r,
          p,ans,tl,tr,tail.even.2.2.2.1,tail.even.2.2.2.2,tail.refs.2.2.1,tail.refs.2.2.2,
          ref.1,ref.2,xl,xr,digs,rfl⟩⟩,by omega⟩
      · obtain ⟨pt,x8,x9,x23,zero,rn,rj,n1,n2,n3,j2,spent⟩ := result
        have restart := sw.again v reg mem x23 rn rj
        have refill : J.Live t {b with q := []} := Live.again (h := {b with q := b.q.tail}) tail v sw.desc mem zero
        have rec' := ih restart refill pt ⟨x8,x9,restart.table⟩ rfl n1 (by omega) (by omega)
          (by dsimp only; omega)
        refine rec'.mono ?_ ?_
        · simp only [price,used] at *
          omega
        · rintro out y cost' m' _ ⟨frame,exit,cap⟩
          exact ⟨wt.trans frame,exit,by simp only [used] at *; omega⟩

theorem most_eq : ∀ (t : Tr) (i : Nat), Z.most t = t.lazyAt (fun _ => 1) i
  | .tip _, _ => by simp [Z.most,Tr.lazyAt]
  | .join _ _ l r, i => by simp [Z.most,Tr.lazyAt,most_eq l (i-1),most_eq r (i-1)]

theorem Valid.entries (v : J.Valid) :
    (htShape J.d.layer).lazyHard (fun _ => 1) J.k = J.space := by
  rw [v.eq,Tr.lazyHard,space,most_eq J.l (J.k-1),most_eq J.r (J.k-1)]

def start (J : Job) : HalfP := ⟨PSt.init J.l,PSt.init J.r,0,[]⟩
def work (J : Job) := J.price (J.l.cap+J.r.cap+1) J.n SKIP_K J.start

theorem Valid.caps (v : J.Valid) (lower : J.d.layer.val < 3) :
    J.n = mTop J.d.layer ∧ 1000000 ≤ J.n ∧ J.n < 2^32 ∧
    J.l.cap ≤ 10260 ∧ J.r.cap ≤ 10260 := by
  have eq := v.eq
  generalize J.d.layer.val = z at eq lower ⊢
  interval_cases z <;> (
    simp only [htShape,htHeight] at eq
    rw [shape,if_neg (by decide)] at eq
    obtain ⟨_,n,l,r⟩ := Tr.join.inj eq
    rw [← n,← l,← r]
    exact ⟨rfl,by decide,by decide,by decide,by decide⟩)

theorem Valid.room (v : J.Valid) (lower : J.d.layer.val < 3) :
    J.work + 130*(J.space+J.n) + SFit.sortBelow false (htShape J.d.layer) + 2000000 ≤
      SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨n,lo,hi,l,r⟩ := v.caps lower
  have h4 := J.d.layer.isLt
  have budget := Wk.sum_tab (show J.d.layer.val < 7 by omega)
  rw [Wk.msSum,if_neg (by omega),if_pos h4,Wk.tabTr,if_pos h4,
    Wk.listBudget,if_pos h4,← show J.k = htHeight J.d.layer from rfl,v.entries] at budget
  simp only [work,price,start,used,Z.have_init,Nat.add_zero,Nat.sub_zero,SKIP_K]
  omega

theorem full_run (hc : Linked im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) J.work fun t y _ calls =>
      MemEqOutside J.writes s t ∧ J.Exit t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have cap := v.caps lower
  have live : J.Live s J.start := by
    rw [v.eq] at initial
    exact ⟨initial,Z.even_init (.join J.m J.n J.l J.r),indexed_init (.join J.m J.n J.l J.r)⟩
  have run := try_run hc v (J.l.cap+J.r.cap+1) a live pc here rfl
    (by omega) cap.2.2.1 (by decide) (by simp [start])
  rw [v.entries,← cap.1,v.eq,fullUP]
  refine run.mono le_rfl ?_
  rintro t y cost m _ ⟨mem,exit,le⟩
  exact ⟨mem,exit,by omega⟩

theorem search_run (hc : Linked im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ i < (J.d.clearEnd-J.d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (J.d.bucket 1+8*i)) = 0) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) J.work fun t y c =>
      MemEqOutside J.writes s t ∧ J.Exit t y ∧
      c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
      c.cycles + SFit.sortBelow false (htShape J.d.layer) + 2000000 ≤
        SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  have run := full_run hc v lower a pc here (WalkPlan.init_tree v.plan zero clear a.desc.1)
  refine SimRun.conseq run le_rfl ?_
  rintro t y c ⟨cost,le,_,cyc,mem,exit,blocks⟩ _
  refine ⟨mem,exit,blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  omega

end Job
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
