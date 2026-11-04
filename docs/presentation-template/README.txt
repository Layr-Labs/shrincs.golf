Use presentation.json as the shape for a sig-golf-presentation fenced JSON block in your public submission note. Replace the example with your scheme and its actual measurements; omit profile entirely if you have no accepting-run measurements.

For a diagram, set "diagram": true and include a sig-golf-svg fenced block containing canonical single-line Base64 static SVG. Use scheme.svg as an example, replacing it with your signature fields, encoding, authentication paths, witness expansion, or public-key layout.

Profiles contain totals over N accepting RISC-V runs: samples=N, instructions={mnemonic: count} with HALT=N, and hashes={input_bit_length: call_count}. Describe sampling in method. Do not pre-average. Cycle accounting includes 300 cycles per 64-byte hash compression, four-cycle multiplication/division instructions, and the witness charge.

JSON and decoded SVG: at most 64 KiB each. SVG must have a viewBox and no scripts or external resources. See ../solver-guide.md for full limits. Presentation data does not affect scoring. Submit it through public notes, not repository-level presentation files.
