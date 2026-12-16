import Q473Plus.Exact.RealizationLie

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

noncomputable def lieImages (p t : ℕ) [Fact p.Prime] (first last middle : Fin n) :
    AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :=
  AddSubgroup.closure {v | ∃ (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
    (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0 ∧
    z ∈ (planeMap first last middle).range.comap (residueReduction p n) ∧ lieAction t A z = v}

theorem generators_le (t : ℕ) (first last middle : Fin n)
    (v : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))
    (hv : generatorImage t first last middle v) :
    v ∈ lieImages p t first last middle := by
  obtain ⟨A,B,C,E,hA,hB,hC,hE,rfl⟩ := hv
  let L := (planeMap first last middle).range.comap (residueReduction p n)
  have plane (a b : ℤ_[p]) : planeMap first last middle (a,b) ∈ L := by
    refine ⟨(PadicInt.toZMod a,PadicInt.toZMod b),?_⟩
    apply Prod.ext <;> funext i <;> simp [planeMap,residueReduction] <;>
      split_ifs <;> simp
  have deep (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) : p • z ∈ L := by
    change residueReduction p n (p • z) ∈ (planeMap first last middle).range
    rw [map_nsmul, show p • residueReduction p n z = 0 by ext <;> simp [nsmul_eq_mul]]
    exact AddSubgroup.zero_mem _
  have mem (X : Matrix (Fin n) (Fin n) ℤ_[p]) (z)
      (hx : (weighted (p : ℤ_[p]) (t/n) (t%n) X).trace = 0) (hz : z ∈ L) :
      lieAction t X z ∈ lieImages p t first last middle :=
    AddSubgroup.subset_closure ⟨X,z,hx,hz,rfl⟩
  apply AddSubgroup.add_mem
  · have h := AddSubgroup.add_mem _ (mem A _ hA (plane 1 0)) (mem B _ hB (plane 0 1))
    have eq : lieAction t A (planeMap first last middle (1,0)) +
        lieAction t B (planeMap first last middle (0,1)) =
        (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last +
          weighted (p : ℤ_[p]) (t/n) (t%n) B i middle,
          fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) A first j) := by
      rw [lie_plane,lie_plane]
      apply Prod.ext <;> funext i <;> simp [weighted]
    rw [eq] at h
    exact h
  · let x : Fin n → ℤ_[p] := fun i => if i = last then 1 else 0
    let y : Fin n → ℤ_[p] := fun j => if j = first then 1 else 0
    have h := AddSubgroup.add_mem _ (mem C _ hC (deep (x,0))) (mem E _ hE (deep (0,y)))
    rw [map_nsmul,map_nsmul,← smul_add] at h
    have eq : lieAction t C (x,0) + lieAction t E (0,y) =
        (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) C i last,
         fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) E first j) := by
      apply Prod.ext <;> funext i <;> simp [lieAction,x,y,mul_ite]
    rw [eq] at h
    exact h

theorem lie_word_index (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ) (ht : n ≤ r * 2 ^ h) :
    ∃ first last middle : Fin n,
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      (lieImages p (r*2^h) first last middle).relIndex
        ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*(r*2^h) - (2*n-2) + w h) := by
  obtain ⟨first,last,middle,J,hf,hl,hm,hJ,idx⟩ :=
    generator_word_index p bits period hq cop hu hun hr frac h ht
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have hs := (orbit bits period hq odd hu hun hr frac h).1
  have h1 : middle ≠ first := by intro e; rw [e] at hm; omega
  have h2 : middle ≠ last := by intro e; rw [e] at hm; omega
  have eq : lieImages p (r*2^h) first last middle = J := by
    apply le_antisymm
    · unfold lieImages
      rw [AddSubgroup.closure_le]
      rintro _ ⟨A,z,hA,hz,rfl⟩
      exact (hJ _).mpr (lie_image_le _ hs first last middle hf hl h1 h2 A hA z hz)
    · exact fun v hv => generators_le _ first last middle v ((hJ _).mp hv)
  exact ⟨first,last,middle,hf,hl,hm,by rw [eq,idx]⟩

/-- A single change of lattice works at all levels. -/
theorem lie_word_all (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r) :
    ∃ first last middle : Fin n,
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      ∀ h : ℕ, (coordinateScale p n (r*2^h)).range.index = p ^ (2*r*2^h) ∧
      (lieImages p (r*2^h) first last middle).relIndex
        ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*r*2^h - (2*n-2) + w h) := by
  have hn := (denominator hq hu hun cop frac).2
  refine ⟨⟨0,by omega⟩, ⟨n-1,by omega⟩, ⟨(n+1)/2-1,by omega⟩,rfl,rfl,rfl,?_⟩
  intro h
  have ht : n ≤ r*2^h := large.trans (Nat.le_mul_of_pos_right r (by positivity))
  obtain ⟨first,last,middle,hf,hl,hm,idx⟩ :=
    lie_word_index p bits period hq cop hu hun hr frac h ht
  rw [mul_assoc 2 r]
  refine ⟨standard_scale_index p n _ (by omega),?_⟩
  rw [show (⟨0,by omega⟩ : Fin n) = first from Fin.ext hf.symm,
    show (⟨n-1,by omega⟩ : Fin n) = last from Fin.ext hl.symm,
    show (⟨(n+1)/2-1,by omega⟩ : Fin n) = middle from Fin.ext hm.symm]
  exact idx

end Q473Plus.Exact.Words
