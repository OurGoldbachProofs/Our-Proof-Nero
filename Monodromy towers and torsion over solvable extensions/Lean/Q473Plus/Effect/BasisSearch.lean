import Q473Plus.Effect.BasisExistence

namespace Q473Plus.Effect.BasisCertificate

def unpack (r : ℕ) (rows : List (List ℤ)) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def pack {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (B i)

theorem unpack_pack {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : unpack r (pack B) = B := by
  ext i j
  simp [unpack, pack]

def pair (r n : ℕ) : Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ :=
  let p := (Encodable.decode n : Option (List (List ℤ) × List (List ℤ))).getD ([], [])
  (unpack r p.1, unpack r p.2)

variable {r a : ℕ} [NeZero a]

theorem terminates (s : Finset (Fin r → ZMod a))
    (hs : ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s ↔ z ∈ H) :
    ∃ n : ℕ, Valid s (pair r n).1 (pair r n).2 := by
  obtain ⟨H, hH⟩ := hs
  obtain ⟨B, C, h⟩ := exists_valid H s hH
  refine ⟨Encodable.encode (pack B, pack C), ?_⟩
  simpa only [pair, Encodable.encodek, Option.getD_some, unpack_pack] using h

def search (s : Finset (Fin r → ZMod a))
    (hs : ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s ↔ z ∈ H) :
    Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ :=
  pair r (Nat.find (terminates s hs))

theorem search_valid (s : Finset (Fin r → ZMod a))
    (hs : ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s ↔ z ∈ H) :
    Valid s (search s hs).1 (search s hs).2 :=
  Nat.find_spec (terminates s hs)

end Q473Plus.Effect.BasisCertificate
