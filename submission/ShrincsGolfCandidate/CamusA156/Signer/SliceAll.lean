-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.FeedRead
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerFeedSources
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

structure Sources (s : MachineState) (r : Salt) (d : Draw) (o : Openings) : Prop
    extends Crown.Ready s d o where
  salt₀ : rd s 4104=saltLo r
  salt₁ : rd s 4112=saltHi r

theorem change_fields (a : LoadedAt s draw) (m : Frame s t) : LoadedAt t draw :=
  a.copy (by
    have : 2832≤params ∧ paramsEnd<2^64:=by decide
    intro i l r _ _;exact m i (by omega) (by omega))

def pointSide (l : Layer):=Passage.coords l ++ ShortDebit.reserve (Passage.targetReg l) 26
def sideCode (l : Layer):=pointSide l ++ loadThree.code

theorem point_side (a : LoadedAt s draw) (l : Layer) :
    Pointed s (pointSide l) 38 (goalAt draw.pos l):=by
  intro h t e
  obtain ⟨r,p,_,m,_⟩:=Passage.coords_run h (change_fields a e) l
  have z : ∀ i,rd ((Passage.targetReg l).next (Passage.setup t l)) i=rd t i:=by
    unfold Passage.targetReg;split <;> exact m
  have valid : (Passage.targetReg l).ok (Passage.setup t l) := by
    unfold Passage.targetReg;split
    · exact ⟨trivial,trivial,trivial,trivial,trivial⟩
    · exact trivial
  have fits : (Passage.targetReg l).cost + 13 + 2 ≤ 0 + 26 := by
    unfold Passage.targetReg;split
    · exact (show 19≤26 by decide)
    · exact (show 18≤26 by decide)
  have j := ShortDebit.run_reserve (a:=Passage.targetReg l) (p:=0) (q:=13) (n:=26)
    h valid (by decide) fits
  exact ⟨_,Runs.seq r j,z,Passage.target_reg p⟩

theorem side (a : Crown.Ready s draw result) (l : Layer) :
    NodeAt s (sideCode l) 43 (Wire.first result l).toNat:=by
  refine (point_side a.fields l).cell ?_ (a.first l)
  have e:=Turn.cache_bounds l
  rw [goalAt];split
  · unfold slot
    have : 2832 ≤ rowBase 3:=by decide
    omega
  · omega

theorem last (a : Crown.Ready s draw result) :
    NodeAt s (direct Crown.lastAt) 10 (Wire.last result).toNat:=
  (literal_point (by decide +kernel : value24 Crown.lastAt=w Crown.lastAt)).cell (by decide) a.last

def linear (p i : Nat):=direct (p+32*i)

theorem chain (a : Crown.Ready s draw result) (e : i<132) :
    NodeAt s (linear output i) 10 (Wire.chainNode result i).toNat:=by
  have g : output=315392:=rfl
  have fixed : ∀ j : Fin 132, value24 (output+32*j.val)=w (output+32*j.val):=by decide +kernel
  exact (literal_point (fixed ⟨i,e⟩)).cell (by change 2832≤output+32*i;omega)
    (a.chains i (by rw [a.count];exact e))

theorem path (a : Crown.Ready s draw result) (e : i<36) :
    NodeAt s (linear Corridor.base i) 10 (Wire.pathNode result i).toNat:=by
  have g : Corridor.base=319616:=rfl
  have fixed : ∀ j : Fin 36, value24 (Corridor.base+32*j.val)=w (Corridor.base+32*j.val):=by decide +kernel
  exact (literal_point (fixed ⟨i,e⟩)).cell (by change 2832≤Corridor.base+32*i;omega)
    (a.siblings i (by rw [a.size];exact e))

theorem read_salt (a : Sources s salt draw result) :
    Read s (direct 4104) 10 (w salt.toNat) (w (salt.toNat/2^64)) (rd s (4104+16)):=by
  have b:=(literal_point (s:=s) (by decide +kernel : value24 4104=w 4104)).read (by unfold Room;decide)
  rw [a.salt₀,show 4104+8=4112 by decide,a.salt₁,saltLo] at b
  change Read _ _ _ (w (salt.toNat%2^64)) _ _ at b
  rw [w_mod] at b
  exact b

theorem nonce (e : i<5) (q : rd s (nonceAt i)=w x) :
    Read s (direct (nonceAt i)) 10 (w x) (rd s (nonceAt i+8)) (rd s (nonceAt i+16)):=by
  rw [← q]
  have fixed : ∀ j : Fin 5, value24 (nonceAt j.val)=w (nonceAt j.val):=by decide +kernel
  exact (literal_point (fixed ⟨i,e⟩)).read (by change Room (nonceAt i);unfold Room nonceAt;omega)

theorem checked :
    (∀ l, Checked (sideCode l) 72) ∧ Checked (direct Crown.lastAt) 16 ∧
    Checked (direct 4104) 16 ∧ (∀ i : Fin 5, Checked (direct (nonceAt i.val)) 16) ∧
    (∀ i : Fin 132, Checked (linear output i.val) 16) ∧
    (∀ i : Fin 36, Checked (linear Corridor.base i.val) 16):=by
  unfold Checked;decide +kernel

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedStep
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def readStep (l : Code) (g : Pack) (_n : Nat) := (l++g.code)++Mill.prepaidDigit

structure Move (g : Pack) (k : Nat) (x y z : Word) (m d : Nat) : Prop where
  execute : ∀ h s, Runs h g.code s (g.next s) 10 2 0 0 0
  keep : ∀ s i,rd (g.next s) i=rd s i
  regs : ∀ s : MachineState,s.getReg .x5=x → s.getReg .x6=y → s.getReg .x7=z →
    (g.next s).getReg .x12=w m ∧ (g.next s).getReg .x13=w d

theorem Read.step (a : Read s l c z₀ z₁ z₂) (b : Move pack n z₀ z₁ z₂ mult cin)
    (e : mult < 2^64) (g : cin < mult) :
    Action s (readStep l pack n) (c+n+7228) (scale cin mult):=by
  intro h t x f held
  obtain ⟨u,r,m,x₀,x₁,x₂⟩:=a h f
  let v := pack.next u
  have same (i : Nat) : rd v i = rd t i := (b.keep u i).trans (m i)
  have eq : Mill.words v 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>same i)
  have loc : Frame t v:=fun i _ _=>same i
  obtain ⟨mulReg,digitReg⟩:=b.regs u x₀ x₁ x₂
  obtain ⟨v',j,i,z⟩:=Mill.prepaid_run (s:=v) (x:=x) h mulReg digitReg e g
    (by unfold Mill.Holds;rw [eq];exact held)
  have run : Runs h (readStep l pack n) t v' 0 0 (c+10+6536) 0 0 :=
    (r.post (b.execute h u)).seq j
  exact ⟨v',run.adjust (by omega) rfl rfl,(f.trans loc).trans i,z⟩

theorem check (a : Checked l k) (b : Checked (pack.reserve n) m) :
    Checked (readStep l pack n) (k+m+34):=by
  obtain ⟨v,w⟩:=b
  rw [Pack.reserve,Emit.valid_append,Bool.and_eq_true] at v
  rw [Pack.reserve,List.length_append] at w
  have body : Checked pack.code m:=⟨v.2,by omega⟩
  exact (a.append body).append Mill.prepaid_checked

def bottomCore (bits : Nat) := many [li .x12 1,shl .x12 .x12 (BitVec.ofNat 6 bits),
  binary .REMU .x13 .x5 .x12]
def bottom := bottomCore 32
def middle := many [li .x12 1,shl .x12 .x12 32,shr .x13 .x5 32]
def upperPart (bits : Nat) := many [li .x12 1,shl .x12 .x12 (BitVec.ofNat 6 bits),
  binary .REMU .x13 .x6 .x12]

theorem middle_move (x : Nat) : Move middle 5 (w x) z₁ z₂ (2^32) (x/2^32%2^32):=by
  refine ⟨fun h st=>((middle).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 5≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s r _ _
  have e : w 1 <<< (32:Nat)=w (2^32):=by rw [w_shl,Nat.one_mul]
  refine ⟨e,?_⟩
  change s.getReg .x5 >>> (32:Nat)=_
  rw [r,Unpack.shr_word]
  exact congrArg w (show (w x).toNat/2^32=x/2^32%2^32 from Nat.mod_mul_right_div_self x (2^32) (2^32))

theorem pow_lt (b : bits < 64) : 2^bits < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) b

theorem lo_mod (x : Nat) (b : bits < 64) : (w x).toNat%2^bits=x%2^bits:=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 b.le)

theorem upper_move (x : Nat) (b : bits < 64) :
    Move (upperPart bits) 8 z₀ (w x) z₂ (2^bits) (x%2^bits):=by
  refine ⟨fun h st=>((upperPart bits).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 8≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ r _
  have e : w 1 <<< (BitVec.ofNat 6 bits).toNat=w (2^bits):=by
    rw [w_shl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.one_mul]
  refine ⟨e,?_⟩
  change rv64_remu (s.getReg .x6) (w 1 <<< (BitVec.ofNat 6 bits).toNat)=_
  rw [e,r,Upper.rem_word _ (Nat.two_pow_pos _) (pow_lt b),lo_mod x b]

theorem bottom_aux (x : Nat) (b : bits < 64) :
    Move (bottomCore bits) 8 (w x) z₁ z₂ (2^bits) (x%2^bits):=by
  refine ⟨fun h st=>((bottomCore bits).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 8≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s r _ _
  have e : w 1 <<< (BitVec.ofNat 6 bits).toNat=w (2^bits):=by
    rw [w_shl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.one_mul]
  refine ⟨e,?_⟩
  change rv64_remu (s.getReg .x5) (w 1 <<< (BitVec.ofNat 6 bits).toNat)=_
  rw [e,r,Upper.rem_word _ (Nat.two_pow_pos _) (pow_lt b),lo_mod x b]

theorem bottom_move (x : Nat) : Move bottom 8 (w x) z₁ z₂ (2^32) (x%2^32):=
  bottom_aux x (by decide : 32<64)

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedPieces
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def lower64 (l : Code) := readStep l middle 5 ++ readStep l bottom 8
def lowerCode (l : Code) (k : Nat) := readStep l (upperPart k) 8 ++ lower64 l
def lowerFee (c : Nat):=c+8+7228+(c+5+7228+(c+8+7228))

theorem low64 (a : Read s l c (w x) z₁ z₂) :
    Action s (lower64 l) (c+5+7228+(c+8+7228)) (scale (x%2^64) (2^64)):=by
  have u:=a.step (middle_move x) (by decide) (Nat.mod_lt _ (by decide))
  have v:=a.step (bottom_move x) (by decide) (Nat.mod_lt _ (by decide))
  have r:=Mill.pair u v
  rw [← Nat.mod_mul] at r
  exact r

theorem lower_run (a : Read s l c (w x) (w (x/2^64)) z₂) (b : bits < 64) :
    Action s (lowerCode l bits) (lowerFee c) (scale (x%2^(64+bits)) (2^(64+bits))):=by
  have u:=a.step (upper_move (x/2^64) b) (pow_lt b) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have r:=Mill.pair u (low64 a)
  rw [← Nat.mod_mul,← Nat.pow_add] at r
  exact r

theorem check_low (a : Checked l k) (b : Checked ((upperPart bits).reserve 8) 8) :
    Checked (lowerCode l bits) (k+8+34+(k+8+34+(k+8+34))):=by
  have p : Checked (middle.reserve 5) 8 ∧ Checked (bottom.reserve 8) 8:=by
    unfold Checked;decide +kernel
  exact (check a b).append ((check a p.1).append (check a p.2))

def saltCode:=lowerCode (direct 4104) 33
def chainCode (i : Nat):=lowerCode (linear output i) 57

theorem salt_run (a : Sources s salt draw result) :
    Action s saltCode (lowerFee 10) (scale salt.toFin.val (2^97)):=by
  have r:=lower_run (read_salt a) (by decide : 33<64)
  rw [Nat.mod_eq_of_lt (show salt.toNat<2^(64+33) from salt.isLt)] at r
  exact r

theorem chain_low (r : Salt) (d : Draw) (o : Openings) (i : Fin 132) :
    ((Wire.value r d o).chain i).lo.val=(Wire.chainNode o i.val).toNat%2^121:=by
  exact Nat.mod_mul_right_mod (Wire.chainNode o i.val).toNat (2^121) 156

theorem chain_run (a : Sources s salt draw result) (i : Fin 132) :
    Action s (chainCode i.val) (lowerFee 10)
      (scale ((Wire.value salt draw result).chain i).lo.val (2^121)):=by
  rw [chain_low]
  exact lower_run (chain a.toReady i.isLt) (by decide : 57<64)

theorem low_checked : Checked saltCode 174 ∧ ∀ i : Fin 132, Checked (chainCode i.val) 174:=
  ⟨check_low checked.2.2.1 (by unfold Checked;decide +kernel),
    fun i=>check_low (checked.2.2.2.2.1 i) (by unfold Checked;decide +kernel)⟩

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedHigh
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

theorem join_upper (a : Nat) (b : bits + k=64) :
    (w a).toNat / 2^bits + a / 2^64 * 2^k=a/2^bits:=by
  have e : 2^64=(2:Nat)^bits*2^k:=by rw [← Nat.pow_add,b]
  change a%2^64/2^bits+_=_
  rw [e,Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,
    Nat.mul_comm _ (2^k),Nat.mod_add_div]

theorem read_upper (x : Nat) (b : bits + k=64) (l : bits < 64) (r : k<64) :
    (w (x/2^64) >>> (BitVec.ofNat 6 bits).toNat) +
      (w (x/2^128) <<< (BitVec.ofNat 6 k).toNat)=w (x/2^(64+bits)):=by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,
    Unpack.shr_word,w_shl,w_add]
  have eq : x/2^128=x/2^64/2^64:=by rw [Nat.div_div_eq_div_mul,← Nat.pow_add]
  rw [eq,join_upper _ b,Nat.div_div_eq_div_mul,← Nat.pow_add]

def high (bits k : Nat) := many [li .x12 156,shr .x14 .x6 (BitVec.ofNat 6 bits),
  shl .x15 .x7 (BitVec.ofNat 6 k),binary .ADD .x14 .x14 .x15,
  binary .REMU .x13 .x14 .x12]

theorem high_move (x : Nat) (b : bits + k=64) (l : bits < 64) (r : k<64)
    (e : x/2^(64+bits)<2^64) :
    Move (high bits k) 10 z₀ (w (x/2^64)) (w (x/2^128)) 156 (x/2^(64+bits)%156):=by
  refine ⟨fun h st=>((high bits k).run h st ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 10≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ u v
  refine ⟨rfl,?_⟩
  change rv64_remu ((s.getReg .x6 >>> (BitVec.ofNat 6 bits).toNat) +
    (s.getReg .x7 <<< (BitVec.ofNat 6 k).toNat)) (w 156)=_
  rw [u,v,read_upper _ b l r,remN e (by decide) (by decide)]

def chainHigh (i : Nat):=readStep (linear output i) (high 57 7) 10
def pathHigh (i : Nat):=readStep (linear Corridor.base i) (high 56 8) 10

theorem chain_hi (r : Salt) (d : Draw) (o : Openings) (i : Fin 132) :
    ((Wire.value r d o).chain i).hi.val=(Wire.chainNode o i.val).toNat/2^121%156:=
  Nat.mod_mul_right_div_self (Wire.chainNode o i.val).toNat (2^121) 156

theorem chain_high (a : Sources s salt draw result) (i : Fin 132) :
    Action s (chainHigh i.val) 7248
      (scale ((Wire.value salt draw result).chain i).hi.val 156):=by
  rw [chain_hi]
  have z : (Wire.chainNode result i.val).toNat < 2^129:=(Wire.chainNode result i.val).isLt
  have k:=chain a.toReady i.isLt
  unfold NodeAt at k
  exact k.step (high_move _ (by decide : 57+7=64) (by decide) (by decide) (by omega))
    (by decide) (Nat.mod_lt _ (by decide))

theorem path_high (a : Sources s salt draw result) (i : Fin 36) :
    Action s (pathHigh i.val) 7248
      (scale ((Wire.value salt draw result).matched i).val 156):=by
  have z : (Wire.pathNode result i.val).toNat < 2^129:=(Wire.pathNode result i.val).isLt
  have k:=path a.toReady i.isLt
  unfold NodeAt at k
  exact k.step (high_move _ (by decide : 56+8=64) (by decide) (by decide) (by omega))
    (by decide) (Nat.mod_lt _ (by decide))

theorem high_checked : (∀ i : Fin 132, Checked (chainHigh i.val) 60) ∧
    (∀ i : Fin 36, Checked (pathHigh i.val) 60):=by
  have t : Checked ((high 57 7).reserve 10) 10 ∧ Checked ((high 56 8).reserve 10) 10:=by
    unfold Checked;decide +kernel
  exact ⟨fun i=>check (checked.2.2.2.2.1 i) t.1,fun i=>check (checked.2.2.2.2.2 i) t.2⟩

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedFold
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def descend (f : Nat → Code) : Nat → Code
  | 0=>[]
  | n+1=>f n++descend f n

theorem descend_head (f : Nat → Code) (n : Nat) :
    descend f (n+1)=descend (fun i=>f (i+1)) n++f 0:=by
  induction n with
  | zero=>simp only [descend,List.append_nil,List.nil_append]
  | succ m ih=>rw [descend,ih,← List.append_assoc];rfl

theorem fold_ok {f : Nat → Code} (a : ∀ i : Fin n, Checked (f i.val) k) :
    Checked (descend f n) (k*n):=by
  induction n with
  | zero=>exact ⟨rfl,by simp [descend]⟩
  | succ n ih=>
    rw [descend,Nat.mul_succ,Nat.add_comm]
    exact (a ⟨n,by omega⟩).append (ih (fun i=>a i.castSucc))

theorem fold (f : Nat → Code) (d : Fin n → Fin r)
    (a : ∀ i, Action s (f i.val) c (scale (d i).val r)) :
    Action s (descend f n) (c*n) (radixFold d):=by
  induction n generalizing f with
  | zero=>
    rw [Nat.mul_zero,descend]
    exact Mill.Action.idle
  | succ n ih=>
    rw [descend_head,Nat.mul_succ]
    have k:=ih (fun j=>f (j+1)) (fun j=>d j.succ) (fun j=>a j.succ)
    exact k.seq (a 0)

def chains:=descend chainCode 132
def tops:=descend chainHigh 132
def matchesCode:=descend pathHigh 36

theorem fold_run (a : Sources s salt draw result) :
    let v:=Wire.value salt draw result
    Action s chains (lowerFee 10*132) (radixFold (fun i=>(v.chain i).lo)) ∧
    Action s tops (7248*132) (radixFold (fun i=>(v.chain i).hi)) ∧
    Action s matchesCode (7248*36) (radixFold v.matched) :=
  ⟨fold _ _ (chain_run a),fold _ _ (chain_high a),fold _ _ (path_high a)⟩

theorem sizes : Checked chains 22968 ∧ Checked tops 7920 ∧ Checked matchesCode 2160:=
  ⟨fold_ok low_checked.2,fold_ok high_checked.1,fold_ok high_checked.2⟩

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSpoolIndex
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources descend)
open A156.Flow (f1 f3)
open R1R2.Wire (offset)
namespace Spool

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits shift : Nat} {pack : Pack}

variable {flags : Position} {idx : Fin 36}

def loc (a b : Route156.Flag) := a.val*2^3 + b.val*2^2
def raw (i : Nat) := Route156.matched 0 0 i + 16*Route156.matched 0 1 i +
  256*Route156.matched 1 0 i + 4096*Route156.matched 1 1 i

theorem lookup : ∀ j : Fin 36, raw j.val < 2^22 ∧ ∀ a b : Route156.Flag,
    loc a b < 64 ∧ (raw j.val/2^loc a b)%16=Route156.matched a b j.val:=by decide +kernel

def tabulate := many [li .x18 959,binary .SLTU .x19 .x18 .x5,li .x18 311,
  binary .SLTU .x20 .x18 .x7,shl .x19 .x19 3,shl .x20 .x20 2,
  binary .ADD .x21 .x19 .x20]

theorem bit (e : x<2^64) (b : y < 2^64) :
    (if BitVec.ult (w y) (w x) then (1:Word) else 0)=
      w (if x<y+1 then 0 else 1):=by
  simp only [w_ult b e,decide_eq_true_eq];split_ifs <;> first | omega | rfl

theorem reg (a : Passage.Fields s p₀) :
    (tabulate.next s).getReg .x21=w (loc (f1 p₀) (f3 p₀)):=by
  have b:=p₀.f1.isLt
  have k:=p₀.f3.isLt
  have t : (tabulate.next s).getReg .x21 = (((if BitVec.ult (w 959) (s.getReg .x5) then (1:Word) else 0) <<< (3:Nat)) + ((if BitVec.ult (w 311) (s.getReg .x7) then (1:Word) else 0) <<< (2:Nat))):=rfl
  rw [t,a.f1,a.f3,bit (by omega) (by decide),bit (by omega) (by decide),
    w_shl,w_shl,w_add]
  have f : (f1 p₀).val=(if p₀.f1.val<959+1 then 0 else 1):=by
    unfold f1;split_ifs <;> first | rfl | omega
  have u : (f3 p₀).val=(if p₀.f3.val<311+1 then 0 else 1):=by
    unfold f3;split_ifs <;> first | rfl | omega
  rw [loc,f,u]

theorem tabulate_run (h : Hash) (s : MachineState) :
    Exec h (tabulate.reserve 9) s (tabulate.next s) 9 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem tabulate_clobber (s : MachineState) : Clobber s (tabulate.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

def extract (i : Nat):=many [literal .x22 (raw i),binary .SRL .x22 .x22 .x21,li .x23 16,
  binary .REMU .x21 .x22 .x23]

theorem extract_value (r : s.getReg .x21=w (loc (f1 p₀) (f3 p₀))) (i : Fin 36) :
    ((extract i.val).next s).getReg .x21=w (Wire.b p₀ i.val):=by
  obtain ⟨b,g⟩:=lookup i
  obtain ⟨l,e⟩:=g (f1 p₀) (f3 p₀)
  change rv64_remu (w (raw i.val%2^22) >>> ((s.getReg .x21).toNat%64)) (w 16)=_
  rw [Nat.mod_eq_of_lt b,r,w_nat (by omega),Nat.mod_eq_of_lt l,Unpack.shr_word,
    w_nat (by omega),remN (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega))
      (by decide) (by decide),e]
  rfl

def indexCode (i : Nat):=Passage.readFields.reserve 16 ++ tabulate.reserve 9 ++ (extract i).reserve 11
theorem index_run (a : LoadedAt s draw) (h : Hash) (i : Fin 36) :
    ∃ t, Exec h (indexCode i.val) s t 36 0 0 ∧ (∀ j,rd t j=rd s j) ∧
      t.getReg .x21=w (Wire.b draw.pos i.val):=by
  obtain ⟨r,p⟩:=Passage.fields_run h a
  have g (u : MachineState) : Exec h ((extract i.val).reserve 11) u ((extract i.val).next u) 11 0 0 :=
    Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (show 11≤11 by decide)
  exact ⟨_,(r.pre (tabulate_run h _)).pre (g _),fun _=>rfl,extract_value (reg p) i⟩

end Spool

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSpoolAll
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources descend)
open A156.Flow (f1 f3)
open R1R2.Wire (offset)
namespace Spool

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits shift : Nat} {pack : Pack}

variable {flags : Position} {idx : Fin 36}

def trim (p : Nat) := many [literal .x24 p,fetch .x14 .x24 0,li .x15 1,
  li .x18 32,binary .SUB .x18 .x18 .x21,binary .SLL .x12 .x15 .x18,
  binary .SRL .x17 .x14 .x21,binary .REMU .x13 .x17 .x12]

def headCode (i : Nat) := (indexCode i++(trim (Corridor.base+32*i)).reserve 15)++Mill.digit

theorem trim_result (x : Nat) (b : bits ≤ 9) :
    let m:=w 1 <<< ((w 32-w bits).toNat%64)
    m=w (2^(32-bits)) ∧
    rv64_remu (w x >>> ((w bits).toNat%64)) m=w (x%2^32/2^bits):=by
  have d : w 1 <<< ((w 32-w bits).toNat%64)=w (2^(32-bits)):=by
    rw [Ranker.low_sub (by omega),w_nat (by omega),Nat.mod_eq_of_lt (by omega),w_shl,Nat.one_mul]
  refine ⟨d,?_⟩
  rw [d,w_nat (by omega),Nat.mod_eq_of_lt (by omega),Unpack.shr_word,
    remN (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (w x).isLt) (Nat.two_pow_pos _)
      (Feed.pow_lt (by omega)),← Nat.mod_mul_right_div_self,
    ← Nat.pow_add,show bits+(32-bits)=32 by omega,Feed.lo_mod x (by decide)]

theorem take_head (h : Hash) (r : s.getReg .x21=w bits) (b : bits ≤ 9)
    (e : rd s p=w x) (k : p<2^22) (y : p%8=0) :
    let t:=(trim p).next s
    Exec h ((trim p).reserve 15) s t 15 0 0 ∧ (∀ i,rd t i=rd s i) ∧
    t.getReg .x12=w (2^(32-bits)) ∧ t.getReg .x13=w (x%2^32/2^bits):=by
  have ok : (trim p).ok s:=by
    change True ∧ 
      accessValid (w (p%2^22) + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    rw [Nat.mod_eq_of_lt k,w_add,Nat.add_zero]
    exact ⟨trivial,access (by omega) y,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have v : ((trim p).next s).getReg .x12 = (w 1 <<< ((w 32 - s.getReg .x21).toNat%64)) ∧
    ((trim p).next s).getReg .x13 = (rv64_remu ((s.getMem (w (p%2^22) + w 0) >>> ((s.getReg .x21).toNat%64))) ((w 1 <<< ((w 32 - s.getReg .x21).toNat%64)))):=⟨rfl,rfl⟩
  rw [r,Nat.mod_eq_of_lt k,w_add p,Nat.add_zero,as_rd,e] at v
  obtain ⟨u,j⟩:=trim_result x b
  exact ⟨Pack.exec h ok (by decide) (show 15≤15 by decide),fun _=>rfl,
    v.1.trans u,v.2.trans j⟩

theorem head_run (a : Sources s salt draw result) (i : Fin 36) :
    let b:=Wire.b draw.pos i.val
    Action s (headCode i.val) (36+15+7228)
      (scale ((Wire.pathNode result i.val).toNat%2^32/2^b) (2^(32-b))):=by
  have lim:=Wire.matched_le draw.pos i.isLt
  have g : Corridor.base=319616:=rfl
  have f:=i.isLt
  have cell:=a.siblings i.val (by rw [a.size];exact i.isLt)
  have z:=cell.words.lo
  rw [low,Dir.low,Feed.w_mod] at z
  dsimp only
  apply Mill.Prepare.action (l:=indexCode i.val++(trim (Corridor.base+32*i.val)).reserve 15)
    _ (Feed.pow_lt (by omega))
  · apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro h t k
    obtain ⟨u,r,m,e⟩:=index_run (Feed.change_fields a.fields k) h i
    have p:=((m _).trans (k (Corridor.base+32*i.val) (by omega) (by omega))).trans z
    obtain ⟨q,w,v⟩:=take_head h e lim p (by omega) (by omega)
    exact ⟨_,r.pre q,fun j=>(w j).trans (m j),v⟩

def midCode (i : Nat) :=
  let l:=Feed.linear Corridor.base i
  Feed.readStep l (Feed.upperPart 56) 8 ++ Feed.readStep l Feed.middle 5
def portion (i : Nat):=midCode i++headCode i

theorem mid_run (a : Sources s salt draw result) (i : Fin 36) :
    Action s (midCode i.val) (10+8+7228+(10+5+7228))
      (scale ((Wire.pathNode result i.val).toNat/2^32 % 2^88) (2^88)):=by
  have q:=Feed.path a.toReady i.isLt
  unfold Feed.NodeAt at q
  have e:=q.step (Feed.upper_move _ (by decide : 56<64)) (by decide) (Nat.mod_lt _ (by decide))
  have f:=q.step (Feed.middle_move _) (by decide) (Nat.mod_lt _ (by decide))
  have r:=Mill.pair e f
  have co (y : Nat) : y/2^64=y/2^32/2^32:=by
    rw [Nat.div_div_eq_div_mul,← Nat.pow_add]
  rw [co,← Nat.mod_mul] at r
  exact r

theorem joint (x : Nat) (e : bits ≤ 9) :
    x%2^32/2^bits+2^(32-bits)*(x/2^32%2^88)=x%2^120/2^bits:=by
  have f : 2^32=(2:Nat)^bits*2^(32-bits):=by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have h : 2^120=(2:Nat)^32*2^88:=by rw [← Nat.pow_add]
  rw [h,Nat.mod_mul]
  conv => rhs;lhs;rhs;lhs; rw [f]
  rw [Nat.mul_assoc (2^bits),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

theorem portion_run (a : Sources s salt draw result) (i : Fin 36) :
    Action s (portion i.val) 21768 (scale (Wire.middle draw.pos result i.val)
      (2^Wire.width draw.pos i.val)):=by
  have b:=Wire.matched_le draw.pos i.isLt
  have r:=Mill.pair (mid_run a i) (head_run a i)
  have x : 32-Wire.b draw.pos i.val +88=Wire.width draw.pos i.val:=by
    change _=120-Wire.b draw.pos i.val
    omega
  rw [joint _ b,← Nat.pow_add,x] at r
  exact r

theorem collect (a : Sources s salt draw result) (b : n ≤ 36) :
    Action s (descend portion n) (21768*n)
      (scale (Wire.chunks (Wire.width draw.pos) (Wire.middle draw.pos result) n)
        (2^offset (Wire.width draw.pos) n)):=by
  induction n with
  | zero =>
    rw [Nat.mul_zero,descend,Wire.chunks,offset,Nat.pow_zero]
    exact Mill.Action.idle.adjust le_rfl (by intro v;simp [scale])
  | succ n ih=>
    rw [descend,Nat.mul_succ,Nat.add_comm,Wire.chunks,offset,Nat.pow_add]
    exact Mill.pair (portion_run a ⟨n,b⟩) (ih (by omega))

def stream :=descend portion 36

theorem run (a : Sources s salt draw result) :
    Action s stream (21768*36)
      (scale (Wire.value salt draw result).stream.toNat (2^4128)):=by
  have r:=collect a (Nat.le_refl 36)
  have e : offset (Wire.width draw.pos) 36=4128:=
    (Route156.shape (f1 draw.pos) (f3 draw.pos)).2.1
  rw [← Wire.stream_nat,e] at r
  exact r

theorem head_ok (i : Fin 36) : Checked (headCode i.val) 100:=by
  have g : ∀ j : Fin 36, Checked (indexCode j.val) 51 ∧
      Checked ((trim (Corridor.base+32*j.val)).reserve 15) 15:=by
    unfold Checked;decide +kernel
  exact ((g i).1.append (g i).2).append Mill.checked.2.1

theorem mid_ok (i : Fin 36) : Checked (midCode i.val) 116:=by
  have a := Feed.checked.2.2.2.2.2 i
  have g : Checked ((Feed.upperPart 56).reserve 8) 8 ∧ Checked (Feed.middle.reserve 5) 8:=by
    unfold Checked;decide +kernel
  exact (Feed.check a g.1).append (Feed.check a g.2)

theorem checked : Checked stream 7776:=
  Feed.fold_ok (n:=36) (k:=216) (f:=portion) (fun i=>(mid_ok i).append (head_ok i))

end Spool

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSliceAll
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources Read NodeAt)
namespace Slice

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def half := 2^32
def hiWord (x : Nat):=x/2^64
def first (x den : Nat):=(hiWord x%den)*half+(x/half%half)
def second (x den : Nat):=(first x den%den)*half+(x%half)

theorem divide_more (x y : Nat) (g : 0 < den) :
    (x*half+y) / den = (x/den)*half+((x%den)*half+y)/den ∧
    (x*half+y) % den = ((x%den)*half+y)%den:=by
  have e : x*half+y=((x%den)*half+y)+den*(x/den*half):=by
    rw [← Nat.mul_assoc,Nat.add_right_comm,← Nat.add_mul,Nat.mod_add_div]
  rw [e,Nat.add_mul_div_left _ _ g,Nat.add_mul_mod_self_left,Nat.add_comm _ (x/den*half)]
  exact ⟨rfl,rfl⟩

theorem quotient (x : Nat) (g : 0 < den) :
    (first x den/den*half+second x den/den)=(x/den)%2^64:=by
  have eq (z : Nat) : z=z/half*half+z%half:=(Nat.div_add_mod' ..).symm
  have q : x/half=hiWord x*half+x/half%half:=by
    have a:=eq (x/half)
    rw [Nat.div_div_eq_div_mul] at a
    exact a
  have e : x=(hiWord x*half+x/half%half)*half+x%half:=by
    rw [← q];exact eq x
  have mid:=divide_more (hiWord x) (x/half%half) g
  have y:=divide_more (hiWord x*half+x/half%half) (x%half) g
  rw [mid.1,mid.2,← e,Nat.add_mul,Nat.add_assoc, Nat.mul_assoc _ half half] at y
  have bound : ∀ a b : Nat, b < half → (a%den*half+b)/den < half:=by
    intro a b k
    apply Nat.div_lt_of_lt_mul
    have v:=Nat.mul_le_mul_right half (Nat.mod_lt a g)
    rw [Nat.succ_mul] at v
    omega
  have b : first x den/den < half :=
    bound (hiWord x) _ (Nat.mod_lt _ (by unfold half;decide))
  have k : second x den/den < half :=
    bound (first x den) _ (Nat.mod_lt _ (by unfold half;decide))
  have d : first x den/den*half+second x den/den < half*half:=by
    have f:=Nat.mul_le_mul_right half b
    rw [Nat.succ_mul] at f
    omega
  change _=x/den%(half*half)
  rw [y.1,Nat.add_comm (_ * (half*half)) _,Nat.add_mul_mod_self_right]
  exact (Nat.mod_eq_of_lt d).symm

theorem limits (x : Nat) (g : den < 2^32) (p : 0<den) :
    first x den<2^64 ∧ second x den<2^64:=by
  have b (z w : Nat) : z%den*half+w%half<2^64:=by
    have e:=Nat.mod_lt z p
    have k:=Nat.mod_lt w (by decide : 0<2^32)
    unfold half;omega
  exact ⟨b _ _,b _ _⟩

theorem split32 (x : Nat) :
    w x >>> (32:Nat)=w (x/half%half) ∧
    w x-((w x >>> (32:Nat)) <<< (32:Nat))=w (x%half):=by
  have e : (w x).toNat/2^32=x/half%half:=Nat.mod_mul_right_div_self x half half
  rw [Unpack.shr_word,e,w_shl,← Feed.w_mod x]
  constructor
  · rfl
  · have b : x/half%half*2^32 ≤ x%2^64:=by
      have k:=Nat.div_mul_le_self (x%2^64) (2^32)
      change (x%2^64)/2^32=x/half%half at e
      rwa [e] at k
    rw [Ranker.low_sub b]
    exact congrArg w (by unfold half;omega)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def divide := many [shr .x15 .x5 32,shl .x14 .x15 32,binary .SUB .x5 .x5 .x14,
  binary .REMU .x16 .x6 .x9,binary .DIVU .x6 .x6 .x9,shl .x16 .x16 32,
  binary .ADD .x15 .x16 .x15,binary .DIVU .x17 .x15 .x9,binary .REMU .x18 .x15 .x9,
  shl .x18 .x18 32,binary .ADD .x18 .x18 .x5,binary .DIVU .x5 .x18 .x9,
  shl .x17 .x17 32,binary .ADD .x5 .x17 .x5]

theorem divide_regs (s : MachineState) :
    (divide.next s).getReg .x5 = (((rv64_divu ((((rv64_remu (s.getReg .x6) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 >>> (32:Nat)))) (s.getReg .x9)) <<< (32:Nat)) + (rv64_divu ((((rv64_remu ((((rv64_remu (s.getReg .x6) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 >>> (32:Nat)))) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 - ((s.getReg .x5 >>> (32:Nat)) <<< (32:Nat))))) (s.getReg .x9))) ∧
    (divide.next s).getReg .x6 = (rv64_divu (s.getReg .x6) (s.getReg .x9)) ∧
    (divide.next s).getReg .x7 = s.getReg .x7 :=
  ⟨rfl,rfl,rfl⟩

theorem divide_run (h : Hash) (s : MachineState) :
    Exec h (divide.reserve 31) s (divide.next s) 31 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem registers (a : s.getReg .x5=w x) (b : s.getReg .x6=w (x/2^64))
    (c : s.getReg .x9=w den) (k : x < 2^128) (g : den<2^32) (p : 0<den) :
    (divide.next s).getReg .x5=w (x/den) ∧
    (divide.next s).getReg .x6=w (x/den/2^64) ∧ (divide.next s).getReg .x7=s.getReg .x7:=by
  obtain ⟨f,y⟩:=limits x g p
  have z : den<2^64:=by omega
  have n : x/2^64 < 2^64:=by omega
  have l:=split32 x
  obtain ⟨v,j,e⟩:=divide_regs s
  have first_reg :
      (rv64_remu (s.getReg .x6) (s.getReg .x9) <<< (32:Nat))+
      (s.getReg .x5 >>> (32:Nat))=w (first x den):=by
    rw [b,c,a,l.1,remN n p z,w_shl,w_add];rfl
  have second_reg : (rv64_remu (w (first x den)) (s.getReg .x9) <<< (32:Nat))+
      (s.getReg .x5-((s.getReg .x5 >>> (32:Nat)) <<< (32:Nat)))=w (second x den):=by
    rw [c,a,l.2,remN f p z,w_shl,w_add];rfl
  rw [first_reg,second_reg,c,divN f p z,divN y p z,w_shl,w_add] at v
  rw [b,c,divN n p z] at j
  have d : x/2^64/den=x/den/2^64:=by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm (2^64),← Nat.div_div_eq_div_mul]
  refine ⟨?_,?_,e⟩
  · exact v.trans ((congrArg w (quotient x p)).trans (Feed.w_mod _))
  · exact j.trans (congrArg w d)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def alignTop:=many [shr .x14 .x5 19,shl .x15 .x6 45,binary .ADD .x5 .x14 .x15,shr .x6 .x6 19]

theorem shift_down (x : Nat) (e : x<2^128) :
    (w x >>> (19:Nat))+(w (x/2^64) <<< (45:Nat))=w (x/2^19) ∧
    w (x/2^64) >>> (19:Nat)=w (x/2^19/2^64):=by
  have g : x/2^64<2^64:=by omega
  rw [Unpack.shr_word,w_shl,w_add,Feed.join_upper x (by decide : 19+45=64),
    Unpack.shr_word,w_nat g,Nat.div_div_eq_div_mul,Nat.mul_comm (2^64),← Nat.div_div_eq_div_mul]
  exact ⟨rfl,rfl⟩

theorem shift_run (a : Read s l c (w x) (w (x/2^64)) z₂) (e : x<2^128) :
    Read s (l++alignTop.reserve 6) (c+6) (w (x/2^19)) (w (x/2^19/2^64)) z₂:=by
  intro h t f
  obtain ⟨u,r,m,v,j,wz⟩:=a h f
  have k : Exec h (alignTop.reserve 6) u (alignTop.next u) 6 0 0:=
    Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)
  refine ⟨_,r.seq (k.runs 10),m,?_,?_,wz⟩
  · change (u.getReg .x5 >>> (19:Nat))+(u.getReg .x6 <<< (45:Nat))=_
    rw [v,j];exact (shift_down x e).1
  · change u.getReg .x6 >>> (19:Nat)=_
    rw [j];exact (shift_down x e).2

def quotientCode (l : Code) (den : Nat):=l++(literal .x9 den).reserve 5++divide.reserve 31

theorem div_run (a : Read s l c (w x) (w (x/2^64)) z₂)
    (e : x<2^128) (p : 0 < den) (g : den<2^22) :
    Read s (quotientCode l den) (c+5+31) (w (x/den)) (w (x/den/2^64)) z₂:=by
  intro h t f
  obtain ⟨u,r,m,b,j,y⟩:=a h f
  let v:=(literal .x9 den).next u
  have k : Exec h ((literal .x9 den).reserve 5) u v 5 0 0:=
    Pack.exec h trivial (by decide) (show 5≤5 by decide)
  have l : v.getReg .x9=w den:=by
    change w (den%2^22)=w den
    rw [Nat.mod_eq_of_lt g]
  obtain ⟨f₁,f₂,f₃⟩:=registers (s:=v) b j l e (by omega) p
  exact ⟨_,(r.seq (k.runs 10)).seq ((divide_run h v).runs 10),m,f₁,f₂,f₃.trans y⟩
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

open A156.Codec (cap carryRad highRad lowBits)
def stage : Slot → Code
  | .top=>Feed.direct Crown.lastAt ++ alignTop.reserve 6
  | .layer0=>Feed.sideCode 0
  | .layer1=>Feed.sideCode 1
  | .layer2=>Feed.sideCode 2
  | .layer3=>Feed.sideCode 3

def cost (p : Slot) := match p with
  | .top=>16
  | _=>43

def code (p : Slot):=quotientCode (stage p) (carryRad p)

theorem source (a : Crown.Ready s draw result) (p : Slot) :
    Wire.source result p < cap p ∧ cap p < 2^128 ∧
    ∃ z, Read s (stage p) (cost p) (w (Wire.source result p))
      (w (Wire.source result p/2^64)) z:=by
  have el:=a.short
  cases p with
  | top =>
    have b:=Feed.last a
    unfold NodeAt at b
    refine ⟨?_,by decide,_,shift_run b (by omega)⟩
    change (Wire.last result).toNat/2^19 < 156*2^101
    omega
  | layer0=>exact ⟨a.small 0,by decide,_,Feed.side a 0⟩
  | layer1=>exact ⟨a.small 1,by decide,_,Feed.side a 1⟩
  | layer2=>exact ⟨a.small 2,by decide,_,Feed.side a 2⟩
  | layer3=>exact ⟨a.small 3,by decide,_,Feed.side a 3⟩

def amount (o : Openings) (p : Slot) := Wire.source o p / carryRad p

theorem shape (p : Slot) :
    0<carryRad p ∧ carryRad p < 2^22 ∧ 64 ≤ lowBits p ∧ lowBits p < 128 ∧
    0<highRad p ∧ highRad p < 2^22:=by cases p <;> decide

theorem read (a : Crown.Ready s draw result) (p : Slot) :
    ∃ z,Read s (code p) (cost p+5+31) (w (amount result p)) (w (amount result p/2^64)) z:=by
  obtain ⟨e,g,z,b⟩:=source a p
  exact ⟨z,div_run b (e.trans g) (shape p).1 (shape p).2.1⟩

theorem untie (a : Sources s salt draw result) (p : Slot) :
    let t:=(Wire.value salt draw result).quot p
    t.lo.val=amount result p%2^(lowBits p) ∧ t.hi.val=amount result p/2^(lowBits p):=by
  have e:=(source a.toReady p).1
  have j : (Wire.small _ (Wire.cap_pos p) (Wire.source result p)).val=Wire.source result p:=
    Nat.mod_eq_of_lt e
  simp only [Wire.value,A156.Codec.strip,A156.Codec.Split.fromFin,j,amount,true_and]

def bitsAt (p : Slot):=lowBits p-64
def lowCode (p : Slot):=Feed.lowerCode (code p) (bitsAt p)

theorem lower_run (a : Sources s salt draw result) (p : Slot) :
    Action s (lowCode p) 22500 (scale ((Wire.value salt draw result).quot p).lo.val
      (2^(lowBits p))):=by
  obtain ⟨z,e⟩:=read a.toReady p
  have b:=shape p
  have u:=Feed.lower_run e (bits:=bitsAt p) (by unfold bitsAt;omega)
  have d : 64+bitsAt p=lowBits p:=by unfold bitsAt;omega
  rw [d,← (untie a p).1] at u
  exact u.relax (by cases p <;> decide)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

open A156.Codec (cap carryRad highRad lowBits)
def chooseQ (p : Slot) := many [literal .x12 (highRad p),shr .x13 .x6 (BitVec.ofNat 6 (bitsAt p))]
def highCode (p : Slot) := Feed.readStep (code p) (chooseQ p) 6

theorem upper_move (x : Nat) (g : x<2^128) (p : Slot) :
    Feed.Move (chooseQ p) 6 z₀ (w (x/2^64)) z₂ (highRad p) (x/2^(lowBits p)):=by
  have b:=shape p
  have j : bitsAt p<64:=by unfold bitsAt;omega
  have d : 64+bitsAt p=lowBits p:=by unfold bitsAt;omega
  refine ⟨fun h st=>((chooseQ p).run h st ⟨trivial,trivial,trivial⟩ 2).weaken
    (show 6≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ l _
  constructor
  · change w (highRad p%2^22)=w (highRad p)
    rw [Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x6 >>> (BitVec.ofNat 6 (bitsAt p)).toNat=_
    rw [l,Unpack.shr_word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt j,w_nat (by omega),
      Nat.div_div_eq_div_mul,← Nat.pow_add,d]

theorem upper_run (a : Sources s salt draw result) (p : Slot) :
    Action s (highCode p) 7350
      (scale ((Wire.value salt draw result).quot p).hi.val (highRad p)):=by
  obtain ⟨z,e⟩:=read a.toReady p
  obtain ⟨j,k,_⟩:=source a.toReady p
  have b:=shape p
  have g : amount result p < 2^128:=Nat.lt_of_le_of_lt (Nat.div_le_self ..) (j.trans k)
  have y:=((Wire.value salt draw result).quot p).hi.isLt
  rw [(untie a p).2] at y ⊢
  exact (e.step (upper_move _ g p) (by omega) y).relax (by cases p <;> decide)

theorem code_ok (p : Slot) : Checked (code p) 99:=by
  have h : Checked (stage p) 72:=by
    cases p with
    | top=>exact (Feed.checked.2.1.append
        (show Checked (alignTop.reserve 6) 9 by unfold Checked;decide +kernel)).relax (by decide)
    | layer0=>exact Feed.checked.1 0
    | layer1=>exact Feed.checked.1 1
    | layer2=>exact Feed.checked.1 2
    | layer3=>exact Feed.checked.1 3
  have y : Checked ((literal .x9 (carryRad p)).reserve 5) 8:=by cases p <;> unfold Checked <;> decide +kernel
  exact (h.append y).append (show Checked (divide.reserve 31) 19 by unfold Checked;decide +kernel)

theorem checked (p : Slot) : Checked (lowCode p) 423 ∧ Checked (highCode p) 142:=by
  have e : Checked ((Feed.upperPart (bitsAt p)).reserve 8) 8 ∧ Checked ((chooseQ p).reserve 6) 9:=by
    cases p <;> unfold Checked <;> decide +kernel
  exact ⟨Feed.check_low (code_ok p) e.1,Feed.check (code_ok p) e.2⟩
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def copyNonce (r : Nat) := many [literal .x12 r,mv .x13 .x5]
def nonceCode (i r : Nat) := Feed.readStep (Feed.direct (nonceAt i)) (copyNonce r) 6
def nonces:=nonceCode 0 28 ++ nonceCode 4 12 ++ nonceCode 3 9 ++ nonceCode 2 8 ++ nonceCode 1 8

theorem nonce_move (x : Nat) (e : r<2^22) :
    Feed.Move (copyNonce r) 6 (w x) z₁ z₂ r x:=by
  refine ⟨fun h st=>((copyNonce r).run h st ⟨trivial,trivial,trivial⟩ 2).weaken
    (show 6≤10 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s b _ _
  constructor
  · change w (r%2^22)=w r
    rw [Nat.mod_eq_of_lt e]
  · change s.getReg .x5 + 0#64=w x
    rw [b,BitVec.add_zero]

theorem nonce_run (a : i<5) (e : rd s (nonceAt i)=w x) (k : x<r) (g : r<2^22) :
    Action s (nonceCode i r) 7244 (scale x r):=
  (Feed.nonce a e).step (nonce_move x g) (by omega) k

def nFold (v : CodecValue) (x : Nat) := v.nonces.n0.val+8*(v.nonces.n1.val+8*(
  v.nonces.n2.val+9*(v.nonces.n3.val+12*(v.nonces.n4.val+28*x))))

theorem nonce_runs (a : Sources s salt draw result) :
    Action s nonces 36220 (nFold (Wire.value salt draw result)):=by
  have x₄:=nonce_run (by decide : 0<5) a.head (show result.fts.nonce < 28 from a.limit) (by decide)
  have x₃:=nonce_run (by decide : 4<5) (a.nonce 3)
    (show (Wire.rowAt result 3).nonce < 12 from a.max 3) (by decide)
  have x₂:=nonce_run (by decide : 3<5) (a.nonce 2)
    (show (Wire.rowAt result 2).nonce < 9 from a.max 2) (by decide)
  have x₁:=nonce_run (by decide : 2<5) (a.nonce 1)
    (show (Wire.rowAt result 1).nonce < 8 from a.max 1) (by decide)
  have x₀:=nonce_run (by decide : 1<5) (a.nonce 0)
    (show (Wire.rowAt result 0).nonce < 8 from a.max 0) (by decide)
  refine ((((x₄.seq x₃).seq x₂).seq x₁).seq x₀).adjust le_rfl ?_
  intro z
  simp only [nFold,Function.comp_apply,scale,Wire.value,Wire.small,Nat.mod_eq_of_lt
    (show result.fts.nonce < 28 from a.limit),
    Nat.mod_eq_of_lt (show (Wire.rowAt result 3).nonce<12 from a.max 3),
    Nat.mod_eq_of_lt (show (Wire.rowAt result 2).nonce<9 from a.max 2),
    Nat.mod_eq_of_lt (show (Wire.rowAt result 1).nonce<8 from a.max 1),
    Nat.mod_eq_of_lt (show (Wire.rowAt result 0).nonce<8 from a.max 0)]

theorem nonce_ok : Checked nonces 295:=by
  have k (i : Fin 5) (r : Nat) (e : r=8∨r=9∨r=12∨r=28) : Checked (nonceCode i.val r) 59:=by
    exact Feed.check (Feed.checked.2.2.2.1 i) (show Checked ((copyNonce r).reserve 6) 9 by
      rcases e with rfl|rfl|rfl|rfl <;> unfold Checked <;> decide +kernel)
  exact ((((k 0 28 (by decide)).append (k 4 12 (by decide))).append
    (k 3 9 (by decide))).append (k 2 8 (by decide))).append (k 1 8 (by decide))
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value


attribute [local irreducible] Feed.chains Feed.tops Feed.matchesCode Feed.saltCode Spool.stream
  highCode lowCode nonces

def highParts := highCode .layer3 ++ highCode .layer2 ++ highCode .layer1 ++ highCode .layer0 ++ highCode .top
def lowParts := lowCode .layer3 ++ lowCode .layer2 ++ lowCode .layer1 ++ lowCode .layer0 ++ lowCode .top

def highSum (v : CodecValue) (x : Nat):=
  (v.quot .top).hi.val+200*((v.quot .layer0).hi.val+192*((v.quot .layer1).hi.val+
    165*((v.quot .layer2).hi.val+192*((v.quot .layer3).hi.val+158*x))))
def lowSum (v : CodecValue) (x : Nat):=
  (v.quot .top).lo.val+2^84*((v.quot .layer0).lo.val+2^104*((v.quot .layer1).lo.val+
    2^104*((v.quot .layer2).lo.val+2^104*((v.quot .layer3).lo.val+2^104*x))))

theorem high_parts (a : Sources s salt draw result) :
    Action s highParts 36750 (highSum (Wire.value salt draw result)):=
  ((((upper_run a .layer3).seq (upper_run a .layer2)).seq
    (upper_run a .layer1)).seq (upper_run a .layer0)).seq (upper_run a .top)

theorem low_parts (a : Sources s salt draw result) :
    Action s lowParts 112500 (lowSum (Wire.value salt draw result)):=
  ((((lower_run a .layer3).seq (lower_run a .layer2)).seq
    (lower_run a .layer1)).seq (lower_run a .layer0)).seq (lower_run a .top)

theorem parts_ok : Checked highParts 710 ∧ Checked lowParts 2115 :=
  ⟨(((((checked .layer3).2.append (checked .layer2).2).append
    (checked .layer1).2).append (checked .layer0).2).append (checked .top).2),
   (((((checked .layer3).1.append (checked .layer2).1).append
    (checked .layer1).1).append (checked .layer0).1).append (checked .top).1)⟩

def allFields := highParts ++ nonces ++ Feed.matchesCode ++ Feed.tops ++ lowParts ++
  Spool.stream ++ Feed.chains ++ Feed.saltCode
def program := Mill.compute allFields

theorem program_ok : Checked program 44169:=by
  obtain ⟨a,b,c⟩:=Feed.sizes
  obtain ⟨x,y⟩:=parts_ok
  have r:=((((((x.append nonce_ok).append c).append b).append y).append Spool.checked).append
    a).append Feed.low_checked.1
  exact Mill.compute_ok r

open Mill (compute zero_run stop_run words words_copy exact_bytes Holds)

theorem compute_run {f : Nat→Nat} (h : Hash) (a : Action s l c f)
    (e : f 0=expectedRank value) :
    ∃ t, Exec h (compute l) s t (3104+c+3) 0 0 ∧ Frame s t ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2747=A156.Codec.encode value := by
  obtain ⟨u,r,m,y⟩:=zero_run h s
  obtain ⟨v,p,m',q⟩:=a h m y
  obtain ⟨t,z,k,b⟩:=stop_run h v
  have eq : words t 80 344=words v 80 344:=words_copy (fun i _ _=>b i)
  rw [e] at q
  refine ⟨t,(r.pre p).pre z,m'.trans (fun i _ _=>b i),k,exact_bytes _ ?_⟩
  unfold Holds;rw [eq];exact q
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def compiled (v : CodecValue) :=
  scale v.salt.val (2^97) ∘ (radixFold (fun i=>(v.chain i).lo) ∘
    (scale v.stream.toNat (2^4128) ∘ (lowSum v ∘ (radixFold (fun i=>(v.chain i).hi) ∘
      (radixFold v.matched ∘ (nFold v ∘ highSum v))))))

attribute [local irreducible] radixFold
theorem encoding (v : CodecValue) : compiled v 0=expectedRank v:=by
  rfl

theorem action (a : Sources s salt draw result) :
    Action s allFields 5077537 (compiled (Wire.value salt draw result)):=by
  obtain ⟨x,y,z⟩:=Feed.fold_run a
  have q:=Feed.salt_run a
  have b : salt.toFin.val=(Wire.value salt draw result).salt.val:=by rw [Wire.value]
  rw [b] at q
  exact (((((((high_parts a).seq (nonce_runs a)).seq z).seq y).seq
    (low_parts a)).seq (Spool.run a)).seq x).seq q

theorem run (h : Hash) (a : Sources s salt draw result) :
    ∃ t, Exec h program s t 5080644 0 0 ∧ Frame s t ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2747=A156.Codec.encode (Wire.value salt draw result):=
  compute_run h (action a) (encoding _)
end

end Slice

end A156.Sign

end

