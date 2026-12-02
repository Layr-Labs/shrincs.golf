/-!
# Reproducible Candidate 1 machine implementation

The C implementation uses the same raw framing, deterministic signing, fixed
public seed (32,...,47), and 5,776-byte wire format as `ShrincsContract`.
Each program starts in fresh memory. Signing reconstructs its own public root.
Only RV64IM instructions and the contest HASH/HALT calls are used; there is no
runtime, filesystem, allocator, host hash implementation, or additional input.

`ShrincsMachine` contains the compiled images and Lean proofs of admission and
instruction decoding. The verifier adds a WOTS-only assembly specialization after
compilation: its 16-byte hash requests use aligned word stores, and its hash
response returns directly in two registers. All shared helpers and original
program counters remain unchanged. The compiler and diagnostic interpreter are not trusted
for certification. Universal refinement, machine resource bounds and security
are still required; the reproduction report explicitly sets `certificate: false`.

## Reproduction

Use the Lean staging setup in `ShrincsSha2Reproduction.lean`, then add this
executable to the staging lakefile (leave the root project pins unchanged):

```lean
lean_exe shrincsMachineTests where
  root := `ShrincsGolfCandidate.ShrincsMachineTests
```

```sh
lake --dir .cache/reference-build build shrincsMachineTests ShrincsGolfCandidate.ShrincsCertification
python3 -m pip install --target .cache/reference-build/toolchain ziglang==0.13.0
python3 - <<'PY_MACHINE'
from pathlib import Path
source = Path('submission/ShrincsGolfCandidate/ShrincsMachineSource.lean').read_text()
code = source.split('# BEGIN REPRODUCTION ' + 'DRIVER\n', 1)[1].split('# END REPRODUCTION ' + 'DRIVER', 1)[0]
Path('.cache/reference-build/machine-reproduce.py').write_text(code)
PY_MACHINE
python3 .cache/reference-build/machine-reproduce.py \
  --zig .cache/reference-build/toolchain/ziglang/zig \
  --trusted .cache/reference-build/.lake/build/bin/shrincsMachineTests
```

The driver extracts the following sources, rebuilds all three images with Zig
0.13.0 / clang 18.1.6, and requires byte-for-byte agreement with the checked-in
Lean images. It rejects ELF images with allocated sections other than `.text`.
On macOS the diagnostic oracle uses CommonCrypto; Linux requires OpenSSL headers
and libcrypto. The diagnostic is separate from the official Linux verifier.

The driver compares generated roots/signatures and exact SHA256-fixture charges,
runs all three programs under three deterministic oracles, tests 33 mutations
covering every signature component, and compares the fast interpreter with
`ShrincsGolf.Riscv.execute`, including complete verification runs. Measurements are
examples, not universal bounds. Memory access validity is checked at every
instruction in the diagnostic runner.

## C source

```c
# BEGIN C SOURCE
/* Candidate 1, raw ShrincsGolf oracle. No host hash, cache, or expanded signature.
 * This is a machine implementation under test, not a refinement certificate.
 * The fixed public seed is the sequence 32,...,47, matching the Lean fixture.
 */
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned long usize;
typedef struct { u8 b[16]; } Node;
typedef struct { u32 layer; u64 tree; u32 kind, keypair, height, index; } Address;

void *memcpy(void *dst, const void *src, usize n) {
  u8 *d = dst; const u8 *s = src;
  for (usize i = 0; i < n; ++i) d[i] = s[i];
  return dst;
}
void *memset(void *dst, int value, usize n) {
  u8 *d = dst;
  for (usize i = 0; i < n; ++i) d[i] = (u8)value;
  return dst;
}
static void copy(u8 *dst, const u8 *src, u32 n) { memcpy(dst, src, n); }
static void seed(u8 *dst) { for (u32 i = 0; i < 16; ++i) dst[i] = 32 + i; }

/* HASH preserves registers and writes exactly 32 answer bytes. */
static void raw(u8 *output, u8 domain, const u8 *payload, u32 length) {
  u8 frame[640] __attribute__((aligned(8)));
  u8 answer[32] __attribute__((aligned(8)));
  u32 bytes = ((length + 68) / 64) * 64;
  memset(frame, 0, bytes);
  frame[0] = domain;
  for (u32 i = 0; i < 4; ++i) frame[1 + i] = length >> (8 * i);
  copy(frame + 5, payload, length);
#ifdef HOST_TEST
  extern void host_hash(u8 *, const u8 *, u32);
  host_hash(answer, frame, bytes);
#else
  register u64 source __asm__("a0") = (u64)frame;
  register u64 count __asm__("a1") = bytes;
  register u64 destination __asm__("a2") = (u64)answer;
  register u64 operation __asm__("t0") = 0;
  __asm__ volatile ("ecall" : "+r"(source), "+r"(count), "+r"(destination), "+r"(operation)
                    : : "memory");
#endif
  copy(output, answer, 32);
}

/* Every constructor in these fixed-parameter programs is compact-representable.
 * ShrincsPublicQueries / ShrincsQueryDomain prove this for the Lean target.
 * A machine refinement must still prove that these C constructors match them.
 */
static Node tweak(Address a, const u8 *values, u32 length, u8 secret) {
  u8 payload[586], answer[32];
  seed(payload);
  u64 low = (u64)a.layer | a.tree << 3 | (u64)a.kind << 39 |
            (u64)a.keypair << 42 | (u64)a.height << 51 | (u64)a.index << 57;
  for (u32 i = 0; i < 8; ++i) payload[16 + i] = low >> (8 * i);
  payload[24] = a.index >> 7;
  payload[25] = a.index >> 15;
  copy(payload + 26, values, length);
  raw(answer, secret, payload, 26 + length);
  Node result; copy(result.b, answer, 16); return result;
}
static Address address(u32 layer, u64 tree, u32 kind, u32 keypair, u32 h, u32 i) {
  Address a = {layer, tree, kind, keypair, h, i}; return a;
}
static Node pair_hash(Address a, Node left, Node right) {
  u8 values[32]; copy(values, left.b, 16); copy(values + 16, right.b, 16);
  return tweak(a, values, 32, 0);
}
static void digits(u8 result[35], Node value) {
  u32 checksum = 0;
  for (u32 i = 0; i < 16; ++i) {
    result[2 * i] = value.b[i] >> 4;
    result[2 * i + 1] = value.b[i] & 15;
    checksum += 30 - result[2 * i] - result[2 * i + 1];
  }
  result[32] = checksum >> 8; result[33] = (checksum >> 4) & 15; result[34] = checksum & 15;
}
static Node chain(Node value, u32 start, u32 end, u32 layer, u64 tree, u32 leaf, u32 i) {
  for (u32 j = start; j < end; ++j)
    value = tweak(address(layer, tree, 0, leaf, i, j), value.b, 16, 0);
  return value;
}
static Node wots_leaf(const u8 *sk, u32 layer, u64 tree, u32 leaf) {
  u8 endpoints[560];
  for (u32 i = 0; i < 35; ++i) {
    Node start = tweak(address(layer, tree, 5, leaf, i, 0), sk, 16, 1);
    Node end = chain(start, 0, 15, layer, tree, leaf, i);
    copy(endpoints + 16 * i, end.b, 16);
  }
  return tweak(address(layer, tree, 1, leaf, 0, 0), endpoints, 560, 0);
}
static Node wots_recover(const u8 *sig, Node message, u32 layer, u64 tree, u32 leaf) {
  u8 d[35], endpoints[560]; digits(d, message);
  for (u32 i = 0; i < 35; ++i) {
    Node start; copy(start.b, sig + 16 * i, 16);
    Node end = chain(start, d[i], 15, layer, tree, leaf, i);
    copy(endpoints + 16 * i, end.b, 16);
  }
  return tweak(address(layer, tree, 1, leaf, 0, 0), endpoints, 560, 0);
}
static void wots_sign(u8 *sig, Node message, const u8 *sk, u32 layer, u64 tree, u32 leaf) {
  u8 d[35]; digits(d, message);
  for (u32 i = 0; i < 35; ++i) {
    Node start = tweak(address(layer, tree, 5, leaf, i, 0), sk, 16, 1);
    Node end = chain(start, 0, d[i], layer, tree, leaf, i);
    copy(sig + 16 * i, end.b, 16);
  }
}
static Node xmss_root(const u8 *sk, u32 layer, u64 tree, u32 height, u32 index) {
  if (!height) return wots_leaf(sk, layer, tree, index);
  Node left = xmss_root(sk, layer, tree, height - 1, 2 * index);
  Node right = xmss_root(sk, layer, tree, height - 1, 2 * index + 1);
  return pair_hash(address(layer, tree, 2, 0, height, index), left, right);
}
static Node fors_root(const u8 *sk, u64 tree, u32 leaf, u32 height, u32 index) {
  if (!height) {
    Node secret = tweak(address(0, tree, 6, leaf, 0, index), sk, 16, 1);
    return tweak(address(0, tree, 3, leaf, 0, index), secret.b, 16, 0);
  }
  Node left = fors_root(sk, tree, leaf, height - 1, 2 * index);
  Node right = fors_root(sk, tree, leaf, height - 1, 2 * index + 1);
  return pair_hash(address(0, tree, 3, leaf, height, index), left, right);
}
static Node climb(Node value, const u8 *auth, u32 levels, u32 index,
                  u32 layer, u64 tree, u32 kind, u32 leaf) {
  for (u32 h = 1; h <= levels; ++h) {
    Node sibling; copy(sibling.b, auth + 16 * (h - 1), 16);
    Address a = address(layer, tree, kind, leaf, h, index >> 1);
    value = index & 1 ? pair_hash(a, sibling, value) : pair_hash(a, value, sibling);
    index >>= 1;
  }
  return value;
}
static void digest(u32 indices[10], u64 *tree, u32 *leaf,
                   const u8 *randomness, const u8 *root, const u8 *message) {
  u8 payload[80], output[32];
  copy(payload, randomness, 16); seed(payload + 16);
  copy(payload + 32, root, 16); copy(payload + 48, message, 32);
  raw(output, 3, payload, 80);
  for (u32 i = 0; i < 10; ++i) {
    indices[i] = 0;
    for (u32 j = 0; j < 13; ++j) {
      u32 bit = i * 13 + j;
      indices[i] = (indices[i] << 1) | ((output[bit / 8] >> (7 - bit % 8)) & 1);
    }
  }
  *tree = 0;
  for (u32 i = 17; i < 22; ++i) *tree = (*tree << 8) | output[i];
  *tree &= (((u64)1 << 36) - 1);
  *leaf = (((u32)output[22] << 8) | output[23]) & 511;
}
static Node recover_fors(const u8 *sig, const u32 indices[10], u64 tree, u32 leaf) {
  u8 roots[160];
  for (u32 i = 0; i < 10; ++i) {
    u32 index = 8192 * i + indices[i];
    Node value = tweak(address(0, tree, 3, leaf, 0, index), sig + 224 * i, 16, 0);
    value = climb(value, sig + 224 * i + 16, 13, index, 0, tree, 3, leaf);
    copy(roots + 16 * i, value.b, 16);
  }
  return tweak(address(0, tree, 4, leaf, 0, 0), roots, 160, 0);
}
static void generate(u8 *root, const u8 *sk) {
  Node value = xmss_root(sk, 4, 0, 9, 0); copy(root, value.b, 16);
}
static void sign(u8 *sig, const u8 *sk, const u8 *message) {
  u8 root[16], payload[64], output[32];
  generate(root, sk);
  copy(payload, sk + 16, 16); memset(payload + 16, 0, 16); copy(payload + 32, message, 32);
  raw(output, 2, payload, 64); copy(sig, output, 16);
  u32 indices[10], leaf; u64 tree; digest(indices, &tree, &leaf, sig, root, message);
  for (u32 i = 0; i < 10; ++i) {
    u32 index = 8192 * i + indices[i];
    for (u32 h = 0; h < 13; ++h) {
      Node sibling = fors_root(sk, tree, leaf, h, (index >> h) ^ 1);
      copy(sig + 16 + 224 * i + 16 + 16 * h, sibling.b, 16);
    }
    Node secret = tweak(address(0, tree, 6, leaf, 0, index), sk, 16, 1);
    copy(sig + 16 + 224 * i, secret.b, 16);
  }
  Node value = recover_fors(sig + 16, indices, tree, leaf);
  u32 offset = 2256;
  for (u32 layer = 0; layer < 5; ++layer) {
    for (u32 h = 0; h < 9; ++h) {
      Node sibling = xmss_root(sk, layer, tree, h, (leaf >> h) ^ 1);
      copy(sig + offset + 560 + 16 * h, sibling.b, 16);
    }
    wots_sign(sig + offset, value, sk, layer, tree, leaf);
    if (layer < 4) {
      value = wots_recover(sig + offset, value, layer, tree, leaf);
      value = climb(value, sig + offset + 560, 9, leaf, layer, tree, 2, 0);
    }
    leaf = tree & 511; tree >>= 9; offset += 704;
  }
}
static int verify(const u8 *sig, const u8 *root, const u8 *message) {
  u32 indices[10], leaf; u64 tree; digest(indices, &tree, &leaf, sig, root, message);
  Node value = recover_fors(sig + 16, indices, tree, leaf);
  for (u32 layer = 0, offset = 2256; layer < 5; ++layer, offset += 704) {
    value = wots_recover(sig + offset, value, layer, tree, leaf);
    value = climb(value, sig + offset + 560, 9, leaf, layer, tree, 2, 0);
    leaf = tree & 511; tree >>= 9;
  }
  u32 different = 0;
  for (u32 i = 0; i < 16; ++i) different |= value.b[i] ^ root[i];
  return different != 0;
}
#ifndef HOST_TEST
__attribute__((used)) int run(void) {
#if PROGRAM == 0
  generate((u8 *)160, (const u8 *)128); return 0;
#elif PROGRAM == 1
  sign((u8 *)224, (const u8 *)128, (const u8 *)192); return 0;
#else
  return verify((const u8 *)224, (const u8 *)160, (const u8 *)192);
#endif
}
__asm__(".section .text.entry,\"ax\",@progbits\n"
        ".globl _start\n_start:\ncall run\nli t0,1\necall\n");
#endif
# END C SOURCE
```

## Linker script

```text
# BEGIN LINKER SCRIPT
ENTRY(_start)
SECTIONS {
 . = 0x1000;
 .text : { KEEP(*(.text.entry)) *(.text .text.*) }
 .rodata : { *(.rodata .rodata.*) }
 .data : { *(.data .data.*) }
 .bss : { *(.bss .bss.*) }
 /DISCARD/ : { *(.comment) *(.riscv.attributes) *(.eh_frame*) }
}
# END LINKER SCRIPT
```

## Diagnostic RV64IM interpreter

```cpp
# BEGIN CPP PROBE
// Diagnostic RV64IM runner. Not the competition verifier or a proof.
// Oracle modes: SHA256(query bytes), constant zero, constant 0xff.
#if defined(__APPLE__)
#include <CommonCrypto/CommonDigest.h>
#else
#include <openssl/sha.h>
#endif
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U = uint64_t;
using S = int64_t;
static U sext(U v, unsigned bits) { return U(S(v << (64-bits)) >> (64-bits)); }
static S signedValue(U v) { S out; std::memcpy(&out, &v, 8); return out; }
int main(int argc, char** argv) {
  try {
    if (argc != 6) throw std::runtime_error("usage: probe image.bin max-steps input-memory.bin output-memory.bin oracle");
    std::ifstream file(argv[1], std::ios::binary);
    std::vector<uint32_t> code;
    for (uint32_t w; file.read(reinterpret_cast<char*>(&w), 4);) code.push_back(w);
    if (code.empty()) throw std::runtime_error("empty image");
    const U limit = std::stoull(argv[2]);
    std::vector<uint8_t> mem(1<<24, 0);
    std::ifstream input(argv[3], std::ios::binary);
    input.read(reinterpret_cast<char*>(mem.data()), mem.size());
    std::string mode=argv[5];
    if (mode!="sha256" && mode!="zero" && mode!="ones") throw std::runtime_error("invalid oracle");
    U minSp=mem.size();
    std::array<U, 32> r{};
    r[2] = mem.size(); // empty data image and zero secret key
    U pc=0x1000, cycles=0, blocks=0, calls=0, steps=0;

    bool success=false;
    auto access = [&](U a, U n) {
      if (n == 0 || a > mem.size() || n > mem.size()-a || a%n != 0)
        throw std::runtime_error("invalid memory access");
    };
    for (; steps < limit;) {
      if (pc < 0x1000 || pc%4 || (pc-0x1000)/4 >= code.size())
        throw std::runtime_error("invalid PC");
      uint32_t w=code[(pc-0x1000)/4];
      unsigned op=w&127, rd=(w>>7)&31, f3=(w>>12)&7;
      unsigned rs1=(w>>15)&31, rs2=(w>>20)&31, f7=w>>25;
      U a=r[rs1], b=r[rs2], out=0, next=pc+4, cost=1;
      U imm=sext(w>>20,12);
      bool write=false;
      steps++;
      if (op==0x73) {
        if (w!=0x73) throw std::runtime_error("unsupported SYSTEM");
        if (r[5]==1) { cycles++; success=(r[10]==0); break; }
        if (r[5]!=0 || r[11]==0 || r[11]%64 || r[10]%8 || r[12]%8 ||
            r[10]>mem.size() || r[11]>mem.size()-r[10] ||
            r[12]>mem.size() || 32>mem.size()-r[12])
          throw std::runtime_error("invalid HASH");
        if (mode=="sha256") {
          uint8_t digest[32];
#if defined(__APPLE__)
          CC_SHA256(mem.data()+r[10],r[11],digest);
#else
          SHA256(mem.data()+r[10],r[11],digest);
#endif
          std::copy(digest,digest+32,mem.begin()+r[12]);
        } else std::fill(mem.begin()+r[12],mem.begin()+r[12]+32,mode=="ones"?255:0);
        calls++;
        blocks+=r[11]/64;
        cost=130*(r[11]/64);
      } else if (op==0x37) { out=sext(w&0xfffff000,32); write=true;
      } else if (op==0x17) { out=pc+sext(w&0xfffff000,32); write=true;
      } else if (op==0x6f) {
        U off=((w>>31)<<20)|(((w>>12)&255)<<12)|(((w>>20)&1)<<11)|(((w>>21)&1023)<<1);
        out=next; next=pc+sext(off,21); write=true;
      } else if (op==0x67 && f3==0) {
        out=next; next=(a+imm)&~U(1); write=true;
      } else if (op==0x63) {
        U off=((w>>31)<<12)|(((w>>7)&1)<<11)|(((w>>25)&63)<<5)|(((w>>8)&15)<<1);
        bool yes;
        switch(f3) {
          case 0: yes=a==b; break; case 1: yes=a!=b; break;
          case 4: yes=signedValue(a)<signedValue(b); break;
          case 5: yes=signedValue(a)>=signedValue(b); break;
          case 6: yes=a<b; break; case 7: yes=a>=b; break;
          default: throw std::runtime_error("invalid branch");
        }
        if(yes) next=pc+sext(off,13);
      } else if (op==3) {
        if(f3>6) throw std::runtime_error("invalid load");
        U n=U(1)<<(f3&3), address=a+imm;
        access(address,n);
        for(U i=0;i<n;i++) out|=U(mem[address+i])<<(8*i);
        if(f3<4) out=sext(out,8*n);
        write=true;
      } else if (op==0x23) {
        if(f3>3) throw std::runtime_error("invalid store");
        U n=U(1)<<f3, off=sext(((w>>25)<<5)|((w>>7)&31),12), address=a+off;
        access(address,n);
        for(U i=0;i<n;i++) mem[address+i]=(b>>(8*i))&255;
      } else if (op==0x13 || op==0x1b) {
        bool word=op==0x1b; unsigned bits=word?32:64, shift=(w>>20)&(bits-1);
        switch(f3) {
          case 0: out=a+imm; break;
          case 1:
            if((w>>(word?25:26))!=0) throw std::runtime_error("invalid SLLI");
            out=a<<shift; break;
          case 2: if(word) throw std::runtime_error("invalid OP-IMM-32"); out=signedValue(a)<signedValue(imm); break;
          case 3: if(word) throw std::runtime_error("invalid OP-IMM-32"); out=a<imm; break;
          case 4: if(word) throw std::runtime_error("invalid OP-IMM-32"); out=a^imm; break;
          case 5: {
            unsigned upper=w>>(word?25:26);
            if(upper!=0 && upper!=(word?32:16)) throw std::runtime_error("invalid shift");
            U source=word?U(uint32_t(a)):a;
            out=upper ? U(signedValue(sext(source,bits))>>shift) : source>>shift;
            break;
          }
          case 6: if(word) throw std::runtime_error("invalid OP-IMM-32"); out=a|imm; break;
          case 7: if(word) throw std::runtime_error("invalid OP-IMM-32"); out=a&imm; break;
        }
        if(word) out=sext(uint32_t(out),32);
        write=true;
      } else if (op==0x33 || op==0x3b) {
        bool word=op==0x3b; unsigned bits=word?32:64;
        U ua=word?uint32_t(a):a, ub=word?uint32_t(b):b;
        S sa=signedValue(sext(ua,bits)), sb=signedValue(sext(ub,bits));
        if(f7==1) {
          cost=4;
          switch(f3) {
            case 0: out=ua*ub; break;
            case 1: if(word) throw std::runtime_error("invalid MULHW"); out=U(((__int128)sa*sb)>>64); break;
            case 2: if(word) throw std::runtime_error("invalid MULHSUW"); out=U(((__int128)sa*(__int128)ub)>>64); break;
            case 3: if(word) throw std::runtime_error("invalid MULHUW"); out=U(((unsigned __int128)ua*ub)>>64); break;
            case 4: out=sb==0 ? ~U(0) : (sa==INT64_MIN && sb==-1 ? ua : U(sa/sb)); break;
            case 5: out=ub==0 ? ~U(0) : ua/ub; break;
            case 6: out=sb==0 ? ua : (sa==INT64_MIN && sb==-1 ? 0 : U(sa%sb)); break;
            case 7: out=ub==0 ? ua : ua%ub; break;
          }
        } else {
          if(f7!=0 && f7!=32) throw std::runtime_error("invalid OP");
          if(f7==32 && f3!=0 && f3!=5) throw std::runtime_error("invalid OP");
          switch(f3) {
            case 0: out=f7?ua-ub:ua+ub; break;
            case 1: out=ua<<(ub%(bits)); break;
            case 2: if(word) throw std::runtime_error("invalid OP-32"); out=sa<sb; break;
            case 3: if(word) throw std::runtime_error("invalid OP-32"); out=ua<ub; break;
            case 4: if(word) throw std::runtime_error("invalid OP-32"); out=ua^ub; break;
            case 5: out=f7?U(sa>>(ub%bits)):ua>>(ub%bits); break;
            case 6: if(word) throw std::runtime_error("invalid OP-32"); out=ua|ub; break;
            case 7: if(word) throw std::runtime_error("invalid OP-32"); out=ua&ub; break;
          }
        }
        if(word) out=sext(uint32_t(out),32);
        write=true;
      } else if(op==0x0f) {
        if(f3!=0) throw std::runtime_error("unsupported fence");
      } else throw std::runtime_error("unsupported instruction "+std::to_string(w));
      if(write && rd) r[rd]=out;
      pc=next; cycles+=cost; minSp=std::min(minSp,r[2]);
    }
    std::ofstream output(argv[4],std::ios::binary);
    output.write(reinterpret_cast<const char*>(mem.data()),mem.size());
    std::cout<<"{\"minSp\":"<<minSp<<",\"steps\":"<<steps<<",\"cycles\":"<<cycles<<",\"compressions\":"<<blocks
      <<",\"hashCalls\":"<<calls<<",\"success\":"<<(success?"true":"false")
      <<",\"pc\":"<<pc<<",\"registers\":[";
    for(unsigned i=0;i<32;i++) std::cout<<(i?",":"")<<r[i];
    std::cout<<"]}\n";
  } catch(const std::exception& e) { std::cerr<<e.what()<<"\n"; return 1; }
}
# END CPP PROBE
```

## Reproduction driver

```python
# BEGIN REPRODUCTION DRIVER
"""Build and test Candidate 1 RV64IM images; this does not produce a certificate."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(*args, **kwargs):
    return subprocess.check_output([str(x) for x in args], text=True, **kwargs)


def section(source, name):
    return source.split("# BEGIN " + name + "\n", 1)[1].split("# END " + name, 1)[0]


def code_bytes(elf):
    data = elf.read_bytes()
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    require(hdr[0][:6] == b"\x7fELF\x02\x01" and hdr[2] == 243 and hdr[4] == 0x1000,
            "expected little-endian ELF64 RISC-V with entry at 0x1000")
    shoff, entsize, count, stridx = hdr[6], hdr[11], hdr[12], hdr[13]
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + j * entsize) for j in range(count)]
    strs = sections[stridx]
    names = data[strs[4]:strs[4] + strs[5]]
    allocated, text = [], None
    for s in sections:
        name = names[s[0]:].split(b"\0")[0].decode()
        if s[2] & 2 and s[5]:
            allocated.append((name, s[3], s[5]))
        if name == ".text":
            text = data[s[4]:s[4] + s[5]]
    require(text is not None and allocated == [(".text", 0x1000, len(text))],
            "image must contain code only, with no relocated data or BSS")
    require(len(text) % 4 == 0, "image contains partial instruction words")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(".cache/candidate1-machine"))
    parser.add_argument("--zig", type=Path, required=True, help="Zig 0.13.0 executable")
    parser.add_argument("--trusted", type=Path, required=True, help="shrincsMachineTests executable")
    parser.add_argument("--cc", default="clang++")
    args = parser.parse_args()
    args.zig, args.trusted = args.zig.resolve(), args.trusted.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    candidate = Path("submission/ShrincsGolfCandidate")
    source = (candidate / "ShrincsMachineSource.lean").read_text()
    require(run(args.zig, "version").strip() == "0.13.0", "use the pinned Zig 0.13.0 compiler")
    for marker, filename in [("C SOURCE", "candidate1.c"), ("LINKER SCRIPT", "candidate1.ld"),
                             ("CPP PROBE", "candidate1-probe.cpp")]:
        (out / filename).write_text(section(source, marker))
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / "zig-global"),
               ZIG_LOCAL_CACHE_DIR=str(out / "zig-local"))
    machine_source = (candidate / "ShrincsMachine.lean").read_text()
    images = {}
    for i, name in enumerate(["keygen", "sign", "verify"]):
        elf = out / f"{name}.elf"
        run(args.zig, "cc", "-target", "riscv64-freestanding", "-mcpu=generic_rv64+m-a-f-d-c",
            "-mabi=lp64", "-O2", "-ffreestanding", "-fno-builtin", "-fno-stack-protector",
            "-fno-jump-tables", "-nostdlib", f"-Wl,-T,{out}/candidate1.ld",
            "-Wl,--gc-sections", "-ffunction-sections", f"-DPROGRAM={i}",
            out / "candidate1.c", "-o", elf, env=env)
        text = code_bytes(elf)
        if name == "verify":
            # Redirect only the WOTS chain call, retaining every original code address.
            # The appended helper is checked by ShrincsWotsChainHelper/Frame/Return.
            # It never changes s0, so omit its unused save and restore. Share
            # the generic helper's stack adjustment and return at PC 7580.
            # Fold three adjacent SLLI-by-11 instructions into SLLI-by-33.
            # Seed each fixed constant with LUI and ADDI, replacing three
            # ADDI-from-zero, SLLI-by-11, ADDI prefixes with two instructions.
            require(len(text) == 3492, "unexpected original verifier size")
            compiled = list(struct.unpack("<873I", text))
            require(compiled[392] == 0x4e0080e7, "unexpected WOTS call instruction")
            compiled[392] = 0x788080e7
            specialized = [
                0xae010113, 0x00056283, 0x00853303, 0x00331313, 0x0062e2b3, 0x01056303, 0x02731313,
                0x0062e2b3, 0x01456303, 0x02a31313, 0x0062e2b3, 0x01856303, 0x03331313, 0x0062e2b3, 0x01c56383,
                0x03939313, 0x0062e2b3, 0x0005b703, 0x0085b783, 0x00022337, 0x21230313, 0x02131313,
                0x00530313, 0x00b31313, 0x20030313, 0x28613c23, 0x0002a337,
                0x29230313, 0x00b31313, 0x41330313, 0x00b31313, 0x49830313, 0x00b31313, 0x4a430313, 0x00b31313,
                0x42330313, 0x2a613023, 0x0000c337, 0xcb830313, 0x00b31313, 0x5a530313, 0x00b31313,
                0x42b30313, 0x02829693, 0x00d36333, 0x2a613423, 0x0182d313, 0x0073d693, 0x0ff6f693, 0x02869693,
                0x00d36333, 0x00f3d693, 0x0ff6f693, 0x03069693, 0x00d36333, 0x03871693, 0x00d36333, 0x2a613823,
                0x00875313, 0x03879693, 0x00d36333, 0x2a613c23, 0x0087d313, 0x2c613023, 0x2c013423, 0x2c013823,
                0x29810513, 0x04000593, 0x27810613, 0x00000293, 0x00000073, 0x27813503, 0x28013583,
                0xed5ff06f
            ]
            text = struct.pack("<" + "I" * (len(compiled) + len(specialized)),
                               *(compiled + specialized))
        image_source = machine_source.split(f"def {name}Image :", 1)[1].split("\n  ]", 1)[0]
        words = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", image_source)]
        require(text == struct.pack("<" + "I" * len(words), *words),
                f"{name} differs from the checked-in Lean image")
        (out / f"{name}.bin").write_bytes(text)
        images[name] = {"bytes": len(text), "sha256": hashlib.sha256(text).hexdigest()}
    command = [args.cc, "-O3", "-std=c++17", "-Wno-deprecated-declarations",
               out / "candidate1-probe.cpp", "-o", out / "probe"]
    if sys.platform != "darwin":
        command.append("-lcrypto")
    run(*command)

    fixture_source = (candidate / "ShrincsRawOracleFixture.lean").read_text()
    def fixture(name):
        return bytes.fromhex(re.search(rf'def {name} : String := "([0-9a-f]+)"', fixture_source)[1])
    root, signature = fixture("rootHex"), fixture("signatureHex")
    keygen = bytearray(160)
    keygen[128:160] = bytes(range(32))
    signing = bytearray(224)
    signing[128:160], signing[192:224] = bytes(range(32)), bytes(range(64, 96))
    (out / "keygen-input.bin").write_bytes(keygen)
    (out / "sign-input.bin").write_bytes(signing)
    verify_inputs = {}
    for mode in ["sha256", "zero", "ones"]:
        memory = bytearray(6000)
        memory[192:224] = bytes(range(64, 96))
        memory[160:176] = root if mode == "sha256" else bytes([0 if mode == "zero" else 255]) * 16
        memory[224:6000] = signature if mode == "sha256" else bytes([0 if mode == "zero" else 255]) * 5776
        verify_inputs[mode] = memory
        (out / f"verify-{mode}-input.bin").write_bytes(memory)

    def probe(name, mode, input_file, label, steps=68719476736):
        output_file = out / f"{label}-output.bin"
        result = json.loads(run(out / "probe", out / f"{name}.bin", steps,
                                input_file, output_file, mode, timeout=240))
        return result, output_file

    def full_case(pair):
        name, mode = pair
        input_file = out / (f"verify-{mode}-input.bin" if name == "verify" else f"{name}-input.bin")
        result, output_file = probe(name, mode, input_file, f"{name}-{mode}")
        require(result["success"], f"{name}/{mode} failed")
        require(result["cycles"] < 68719476736, f"{name}/{mode} exceeds termination cap")
        if name == "verify":
            require(result["cycles"] <= 1155200, "verification exceeds cycle cap")
        else:
            require(result["compressions"] <= (292351 if name == "keygen" else 2086954),
                    f"{name}/{mode} exceeds functional block ceiling")
            a, b = (160, 176) if name == "keygen" else (224, 6000)
            expected = (root if name == "keygen" else signature) if mode == "sha256" else (
                bytes([0 if mode == "zero" else 255]) * (b - a))
            require(output_file.read_bytes()[a:b] == expected, f"{name}/{mode} output mismatch")
        if mode == "sha256":
            expected_counts = {"keygen": (287743, 292351), "sign": (1971931, 1999574),
                               "verify": (1497, 1545)}
            require((result["hashCalls"], result["compressions"]) == expected_counts[name],
                    f"{name} hash charges differ from Lean/Python reference")
        result.update(program=name, oracle=mode)
        return result

    cases = [(name, mode) for mode in ["sha256", "zero", "ones"] for name in ["keygen", "sign", "verify"]]
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        measurements = []
        for result in pool.map(full_case, cases):
            measurements.append(result)
            print(f"PASS {result['program']}/{result['oracle']}: {result['cycles']} cycles", flush=True)

    # Each signature component is checked, along with both other public inputs.
    mutations = [("message", 192), ("root", 160), ("randomizer", 224)]
    for i in range(10):
        mutations += [(f"fors-{i}-secret", 224 + 16 + 224 * i),
                      (f"fors-{i}-auth", 224 + 16 + 224 * i + 16)]
    for i in range(5):
        mutations += [(f"layer-{i}-wots", 224 + 2256 + 704 * i),
                      (f"layer-{i}-auth", 224 + 2256 + 704 * i + 560)]
    rejection_checks = []
    for label, offset in mutations:
        memory = bytearray(verify_inputs["sha256"])
        memory[offset] ^= 1
        file = out / f"mutation-{label}.bin"
        file.write_bytes(memory)
        result, _ = probe("verify", "sha256", file, f"mutation-{label}")
        require(not result["success"] and result["pc"] == 0x100c,
                f"{label} must reject via HALT, not a memory or instruction fault")
        require(result["cycles"] <= 1155200, f"{label} exceeds verification cycle cap")
        rejection_checks.append({"mutation": label, **result})
    print(f"PASS {len(rejection_checks)} altered-input rejection runs", flush=True)

    trusted_checks = []
    checks = [("keygen", 10000, "sha256"), ("sign", 10000, "ones"),
              ("verify", 10000, "sha256"), ("verify", 10000, "zero"),
              ("verify", 4000000, "sha256"), ("verify", 4000000, "zero"),
              ("verify", 4000000, "ones")]
    for name, steps, mode in checks:
        # The trusted executable always loads the SHA256 fixture, including for constant oracles.
        input_file = out / ("verify-sha256-input.bin" if name == "verify" else f"{name}-input.bin")
        trusted = json.loads(run(args.trusted, name, steps, mode, timeout=240))
        fast, _ = probe(name, mode, input_file, f"checkpoint-{name}-{mode}-{steps}", steps)
        require(all(fast[key] == value for key, value in trusted.items()),
                f"trusted interpreter mismatch: {name}/{steps}/{mode}")
        trusted_checks.append({"program": name, "stepLimit": steps, "oracle": mode,
                               "matched": True, "trusted": trusted})
        print(f"PASS trusted interpreter {name}/{steps}/{mode}", flush=True)
    report = {"certificate": False, "compiler": "zig 0.13.0 / clang 18.1.6",
              "images": images, "measurements": measurements,
              "rejectionChecks": rejection_checks, "trustedChecks": trusted_checks}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS reproducible images and diagnostics: {out / 'report.json'}")


if __name__ == "__main__":
    main()
# END REPRODUCTION DRIVER
```
-/
