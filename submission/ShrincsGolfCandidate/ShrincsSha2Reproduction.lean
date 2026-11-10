/-!
# Reproducing the Candidate 1 SHA2 reference checks

This file contains documentation only. The independent generator is embedded here
because the submission source policy admits only Lean modules. It uses Python's
hashlib/hmac and byte-oriented algorithms, independently of the Lean source.
It is a regression oracle, not production cryptography or an acceptance verifier.

From the repository root, after installing the pinned Lean/Lake dependencies:

```sh
python3 - <<'PY_SETUP'
from pathlib import Path
import shutil
root = Path.cwd().resolve()
stage = root / '.cache' / 'reference-build'
stage.mkdir(parents=True, exist_ok=True)
for name in ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'ShrincsGolf.lean']:
    shutil.copyfile(root / name, stage / name)
with (stage / 'lakefile.lean').open('a') as config:
    config.write('\nlean_exe shrincsReferenceTests where\n'
                 '  root := `ShrincsGolfCandidate.ShrincsSha2Tests\n')
for name, target in [('.lake', root / '.lake'), ('ShrincsGolf', root / 'ShrincsGolf'),
                     ('ShrincsGolfCandidate', root / 'submission' / 'ShrincsGolfCandidate')]:
    link = stage / name
    if not link.exists():
        link.symlink_to(target, target_is_directory=True)
source = (root / 'submission/ShrincsGolfCandidate/ShrincsSha2Reproduction.lean').read_text()
begin = '# BEGIN INDEPENDENT GENERATOR' + '\n'
end = '# END INDEPENDENT GENERATOR'
code = source.split(begin, 1)[1].split(end, 1)[0]
(stage / 'reference.py').write_text(code)
PY_SETUP
python3 .cache/reference-build/reference.py .cache/reference-build/fixture
python3 - <<'PY_COMPACT'
from pathlib import Path
import runpy
generator = runpy.run_path('.cache/reference-build/reference.py')
generator['main'].__globals__['OPT_RAND'] = bytes(16)
generator['main'](Path('.cache/reference-build/fixture-zero-randomizer'))
PY_COMPACT
lake --dir .cache/reference-build build ShrincsGolfCandidate.ShrincsSha2Tests
lake --dir .cache/reference-build build shrincsReferenceTests
.lake/build/bin/shrincsReferenceTests --full
python3 verifier/check_submission.py submission
```

The full test recomputes key generation and signing, compares every output byte
with the embedded independent vector, and checks verification and malformed or
modified input rejection. Runtime tests are not used inside any proof term.
For a shorter verification-only run without native compilation, use:
`lake --dir .cache/reference-build env lean --run submission/ShrincsGolfCandidate/ShrincsSha2Tests.lean`.
Native compilation is recommended for full key generation and signing.

The same executable also checks `ShrincsCompact`: the 32-byte secret splits into
SK.seed and SK.prf, the stored public key is the 16-byte root, and the public seed
is a shared protocol parameter. Deterministic signing uses a zero opt_rand and
recomputes the root. Its independent fixture has signature SHA-256
`98b2b19d8309fd88862574666147224b0e221004b315ead4a8d31111902acd69`.
The full run compares every byte of both signature variants. Kernel proofs cover
lossless little-endian conversion, compact honest verification, and injectivity of
the separate raw-oracle request framing below 2^32 payload bytes.

The separate source-policy check validates file layout and imports only. It does
not compile `Solution.lean` or establish competition acceptance.

## Scope and accounting

- The reference target is Table 6 Candidate 1, (h,d,k,a,w)=(45,5,10,13,16).
  It uses SLH-DSA-style WOTS+/FORS, not the experimental C++ WOTS+C/PORS+FP scheme.
- The message interface is the FIPS internal interface, without an external
  context/prehash prefix. The test message is 32 bytes.
- SHA2 public keys contain two 16-byte values: public seed and tree root.
  Expanded secret keys contain four: SK.seed, SK.prf, PK.seed and PK.root.
- The Python generator reuses a cached SHA256 state after the 64-byte public-seed
  prefix. Its counter excludes initializing that state. The Lean reference hashes
  the complete prefix and does not claim the same operation count.
- For this fixture the generator reports keygen=292351, sign=1707516 and
  verify=1502 cached compression blocks. Signing builds the complete final tree.
  The report formula gives sign=1707512 because its message-hash overhead is four
  blocks, whereas this exact 32-byte-message HMAC/H_msg sequence uses eight.
  The report's 2790 worst-case verification formula likewise uses two H_msg blocks;
  this concrete H_msg sequence uses four. Neither formula is a RISC-V bound.
- The contest has a different oracle and fixed 32-byte secret/16-byte public-key
  interface. The functional compact adapter still needs a security argument for
  the shared public seed. `ShrincsOracleWire` proves a request encoding; it does
  not lower the full scheme to oracle queries. That lowering must also count PRF
  and PRF_msg, which the upstream public-hash interface treats as pure functions.
  The whole-scheme oracle model, RISC-V implementation and refinement,
  all-input compression/termination proofs and both 2^40-request security proofs
  remain before `Solution.lean` and `claim.json` can be replaced.
- The pinned upstream `HashSig/SLHDSA/Security.lean` packages primitive families;
  its documentation explicitly says an aggregate EUF-CMA proof requires additional
  games, reductions and query bounds. The correctness proof does not fill that gap.

## Independent generator

```python
# BEGIN INDEPENDENT GENERATOR
"""Independent byte-oriented FIPS-205 internal SHA2 reference, Candidate 1.
Teaching/reproduction code only. Fixed public test seeds; not production key handling.
Parameters and algorithms: FIPS 205 Algorithms 5--20, n=16,h=45,d=5,a=13,k=10,w=16.
"""
import hashlib, hmac, json, struct, sys, time
from pathlib import Path
N, HEIGHT, D, HP, A, K, W, LEN = 16, 45, 5, 9, 13, 10, 16, 35
SK_SEED, SK_PRF, PK_SEED = bytes(range(16)), bytes(range(16, 32)), bytes(range(32, 48))
OPT_RAND, MESSAGE = bytes(range(48, 64)), bytes(range(64, 96))

class Reference:
    def __init__(self, pk_seed):
        self.prefix = hashlib.sha256(pk_seed + bytes(48))
        self.pk_seed = pk_seed
        self.compressions = 0  # fixed cached-prefix initialization excluded

    def thash(self, layer, tree, kind, keypair, word2, word3, data):
        address = struct.pack('>BQBIII', layer, tree, kind, keypair, word2, word3)
        assert len(address) == 22
        digest = self.prefix.copy()
        digest.update(address + data)
        self.compressions += (len(address) + len(data) + 9 + 63) // 64
        return digest.digest()[:N]

    def wots(self, layer, tree, keypair, sk_seed, message=None):
        digits = self.digits(message) if message is not None else None
        endpoints, signature = [], []
        for i in range(LEN):
            value = self.thash(layer, tree, 5, keypair, i, 0, sk_seed)
            for j in range(W):
                if digits is not None and j == digits[i]: signature.append(value)
                if j < W - 1: value = self.thash(layer, tree, 0, keypair, i, j, value)
            endpoints.append(value)
        return self.thash(layer, tree, 1, keypair, 0, 0, b''.join(endpoints)), b''.join(signature)

    @staticmethod
    def digits(message):
        digits = [x for byte in message for x in (byte >> 4, byte & 15)]
        checksum = sum(15 - x for x in digits)
        return digits + [checksum >> 8, checksum >> 4 & 15, checksum & 15]

    def reduce_tree(self, leaves, selected, hash_parent, index_base=0):
        path, level = [], 0
        while len(leaves) > 1:
            if selected is not None: path.append(leaves[selected ^ 1]); selected //= 2
            level += 1
            leaves = [hash_parent(level, (index_base >> level) + i // 2, leaves[i] + leaves[i+1]) for i in range(0,len(leaves),2)]
        return leaves[0], b''.join(path)

    def xmss(self, layer, tree, selected, message, sk_seed):
        leaves, signature = [], b''
        for i in range(1 << HP):
            leaf, sig = self.wots(layer, tree, i, sk_seed, message if i == selected else None)
            leaves.append(leaf)
            if i == selected: signature = sig
        root, path = self.reduce_tree(leaves, selected,
            lambda h, i, pair: self.thash(layer,tree,2,0,h,i,pair))
        return root, signature + path

    def digest(self, randomness, root, message):
        inner = hashlib.sha256(randomness + self.pk_seed + root + message).digest()
        raw = hashlib.sha256(randomness + self.pk_seed + inner + bytes(4)).digest()[:24]
        self.compressions += (48 + len(message) + 9 + 63)//64 + 2
        md, tree, leaf = raw[:17], int.from_bytes(raw[17:22],'big') & ((1<<36)-1), int.from_bytes(raw[22:24],'big') & 511
        md_int = int.from_bytes(md,'big')
        indices = [(md_int >> (136-A*(i+1))) & ((1<<A)-1) for i in range(K)]
        return indices,tree,leaf

    def sign(self, sk_seed, sk_prf, root, message, optrand):
        randomness = hmac.digest(sk_prf,optrand+message,'sha256')[:N]
        self.compressions += (64 + 16 + len(message) + 9 + 63)//64 + 2
        indices,tree,leaf = self.digest(randomness,root,message)
        signature, roots = [randomness], []
        for i,index in enumerate(indices):
            leaves, chosen_secret = [], None
            for j in range(1<<A):
                global_index=i*(1<<A)+j
                secret=self.thash(0,tree,6,leaf,0,global_index,sk_seed)
                if j==index:chosen_secret=secret
                leaves.append(self.thash(0,tree,3,leaf,0,global_index,secret))
            froot,path=self.reduce_tree(leaves,index,
                lambda h,j,pair:self.thash(0,tree,3,leaf,h,j,pair),i*(1<<A))
            signature.append(chosen_secret+path);roots.append(froot)
        value=self.thash(0,tree,4,leaf,0,0,b''.join(roots))
        for layer in range(D):
            value,part=self.xmss(layer,tree,leaf,value,sk_seed)
            signature.append(part)
            leaf,tree=tree & 511,tree >> HP
        assert value==root
        result=b''.join(signature)
        assert len(result)==5776
        return result

    def climb(self, value, auth, index, layer, tree, kind, keypair):
        for height in range(1,len(auth)//N+1):
            sibling=auth[N*(height-1):N*height]
            pair=sibling+value if index & 1 else value+sibling
            index//=2
            value=self.thash(layer,tree,kind,keypair,height,index,pair)
        return value

    def verify(self, signature, root, message):
        if len(signature)!=5776:return False
        indices,tree,leaf=self.digest(signature[:N],root,message)
        offset=N;roots=[]
        for i,index in enumerate(indices):
            index += i*(1<<A)
            value=self.thash(0,tree,3,leaf,0,index,signature[offset:offset+N]);offset+=N
            value=self.climb(value,signature[offset:offset+A*N],index,0,tree,3,leaf);offset+=A*N
            roots.append(value)
        value=self.thash(0,tree,4,leaf,0,0,b''.join(roots))
        for layer in range(D):
            endpoints=[]
            for i,digit in enumerate(self.digits(value)):
                chain=signature[offset:offset+N];offset+=N
                for j in range(digit,15):chain=self.thash(layer,tree,0,leaf,i,j,chain)
                endpoints.append(chain)
            value=self.thash(layer,tree,1,leaf,0,0,b''.join(endpoints))
            value=self.climb(value,signature[offset:offset+HP*N],leaf,layer,tree,2,0);offset+=HP*N
            leaf,tree=tree&511,tree>>HP
        assert offset==len(signature)
        return value==root

def main(out):
    out.mkdir(parents=True,exist_ok=True);start=time.monotonic()
    r=Reference(PK_SEED);root,_=r.xmss(D-1,0,None,None,SK_SEED);kg=r.compressions
    r.compressions=0;signature=r.sign(SK_SEED,SK_PRF,root,MESSAGE,OPT_RAND);sign=r.compressions
    r.compressions=0;assert r.verify(signature,root,MESSAGE);verify=r.compressions
    mutations=[]
    for i in [0,16,32,2256,2816,5760,5775]:
        bad=bytearray(signature);bad[i]^=1
        assert not r.verify(bytes(bad),root,MESSAGE);mutations.append(i)
    assert not r.verify(signature,root,bytes([MESSAGE[0]^1])+MESSAGE[1:])
    assert not r.verify(signature,bytes([root[0]^1])+root[1:],MESSAGE)
    assert not r.verify(signature[:-1],root,MESSAGE)
    for name,data in [('signature.bin',signature),('public-key.bin',PK_SEED+root),('message.bin',MESSAGE),('sk-seed.bin',SK_SEED),('sk-prf.bin',SK_PRF),('opt-rand.bin',OPT_RAND)]:
        (out/name).write_bytes(data)
    result={'parameter_tuple':[45,5,10,13,16],'signature_bytes':len(signature),'public_key':(PK_SEED+root).hex(),'signature_sha256':hashlib.sha256(signature).hexdigest(),'keygen_cached_compressions':kg,'signing_cached_compressions':sign,'verification_cached_compressions':verify,'rejected_signature_mutations':mutations,'seconds':time.monotonic()-start,'accounting':'SHA-256 blocks; excludes the one-time public-prefix initialization. Full-tree signing computes the top root too. This is not the contest oracle/RISC-V counter.'}
    (out/'fixture.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__': main(Path(sys.argv[1]))
# END INDEPENDENT GENERATOR
```
-/
