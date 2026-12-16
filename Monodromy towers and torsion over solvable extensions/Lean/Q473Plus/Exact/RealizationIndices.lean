import Q473Plus.Exact.RealizationWord
import Q473Plus.Exact.RealizationSL

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

noncomputable def matrixImages (S : Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]))
    (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) :
    AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :=
  AddSubgroup.closure {v | ∃ A ∈ S, ∃ z ∈ L,
    ((fun i => ∑ j, A i j * z.1 j), (fun j => -∑ i, A i j * z.2 i)) = v}

theorem matrixImages_top (p n t : ℕ) [Fact p.Prime] :
    matrixImages (weightSL (p : ℤ_[p]) n t) ⊤ = standardImages p n t := by
  unfold matrixImages standardImages
  congr 1
  ext v
  constructor
  · rintro ⟨A,hA,z,_,rfl⟩
    obtain ⟨h,B,rfl⟩ := (weightSL_iff _ _ _).mp hA
    exact ⟨B,z,h,rfl⟩
  · rintro ⟨B,z,h,rfl⟩
    exact ⟨_,(weightSL_iff _ _ _).mpr ⟨h,B,rfl⟩,z,AddSubgroup.mem_top _,rfl⟩

theorem matrixImages_plane (p t : ℕ) [Fact p.Prime] (first last middle : Fin n) :
    matrixImages (weightSL (p : ℤ_[p]) n t)
      ((planeMap first last middle).range.comap (residueReduction p n)) =
      lieImages p t first last middle := by
  unfold matrixImages lieImages
  congr 1
  ext v
  constructor
  · rintro ⟨A,hA,z,hz,rfl⟩
    obtain ⟨h,B,rfl⟩ := (weightSL_iff _ _ _).mp hA
    exact ⟨B,z,h,hz,rfl⟩
  · rintro ⟨B,z,h,hz,rfl⟩
    exact ⟨_,(weightSL_iff _ _ _).mpr ⟨h,B,rfl⟩,z,hz,rfl⟩

theorem matrix_word (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r)
    (S : ℕ → Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]))
    (eq : ∀ h, S h = weightSL (p : ℤ_[p]) n (r*2^h)) :
    ∃ first last middle : Fin n,
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      ∀ h : ℕ, (matrixImages (S h) ⊤).index = p ^ (2*r*2^h) ∧
      (matrixImages (S h) ((planeMap first last middle).range.comap (residueReduction p n))).relIndex
        ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*r*2^h - (2*n-2) + w h) := by
  obtain ⟨first,last,middle,hf,hl,hm,idx⟩ :=
    lie_word_all p bits period hq cop hu hun hr frac large
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  refine ⟨first,last,middle,hf,hl,hm,?_⟩
  intro h
  have hs := (orbit bits period hq odd hu hun hr frac h).1
  rw [eq,matrixImages_top,matrixImages_plane,standardImages_eq p n _ hn hs]
  exact idx h

end Q473Plus.Exact.Words
