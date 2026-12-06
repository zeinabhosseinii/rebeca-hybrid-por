import SendAnalysis

/- Reference encoding for a four-byte little-endian, two's-complement int.
   The native check separately exercises the Java/C++ argument path. -/
namespace AriaArgumentBridge

structure Bytes where
  low : Int
  midLow : Int
  midHigh : Int
  high : Int

def encode (n : Int) : Bytes :=
  ⟨n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256⟩

def unsigned (bytes : Bytes) : Int :=
  bytes.low + 256 * bytes.midLow + 65536 * bytes.midHigh + 16777216 * bytes.high

def signed (bytes : Bytes) : Int :=
  let n := unsigned bytes
  if n ≥ 2147483648 then n - 4294967296 else n

theorem encoded_bytes_in_range (n : Int) :
    let b := encode n
    (0 ≤ b.low ∧ b.low < 256) ∧ (0 ≤ b.midLow ∧ b.midLow < 256) ∧
    (0 ≤ b.midHigh ∧ b.midHigh < 256) ∧ (0 ≤ b.high ∧ b.high < 256) := by
  simp only [encode]
  omega

theorem unsigned_encode (n : Int) : unsigned (encode n) = n % 4294967296 := by
  simp only [encode, unsigned]
  omega

theorem signed_encode (n : Int) (lower : -2147483648 ≤ n) (upper : n < 2147483648) :
    signed (encode n) = n := by
  simp only [signed, unsigned_encode]
  split <;> omega

/-- Assuming the bytes come from the reference encoding of the selected
    argument, the runtime's mask evaluates the intended signed comparison. -/
theorem queued_mask_agrees (op : AriaSendAnalysis.Comparison) (n bound : Int)
    (lower : -2147483648 ≤ n) (upper : n < 2147483648) :
    AriaSendAnalysis.runMask op (signed (encode n)) bound = true ↔ op.holds n bound := by
  rw [signed_encode n lower upper]
  exact AriaSendAnalysis.mask_matches_comparison op n bound

#print axioms signed_encode
#print axioms queued_mask_agrees

end AriaArgumentBridge
