import Q473Plus.Exact.RealizationDigits
import Q473Plus.Exact.RealizationSpan

namespace Q473Plus.Exact.Words

noncomputable def standardImages (p n t : ℕ) [Fact p.Prime] :
    AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :=
  AddSubgroup.closure {v | ∃ (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
    (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0 ∧ lieAction t A z = v}

theorem standardImages_eq (p n t : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (hs : 0 < t % n) :
    standardImages p n t = (coordinateScale p n t).range := by
  apply le_antisymm
  · unfold standardImages
    rw [AddSubgroup.closure_le]
    rintro _ ⟨A,z,_,rfl⟩
    exact action_bound t A z.1 z.2
  · intro v hv
    let first : Fin n := ⟨0,by omega⟩
    let last : Fin n := ⟨n-1,by omega⟩
    let middle : Fin n := ⟨1,by omega⟩
    have hm : middle ≠ first := by
      intro e
      have := congrArg Fin.val e
      simp [middle,first] at this
    have hl : middle ≠ last := by
      intro e
      have := congrArg Fin.val e
      simp only [middle,last] at this
      omega
    obtain ⟨A,B,hA,hB,rfl⟩ := (standard_action t hs first last middle rfl rfl hm hl v).mp hv
    let x : Fin n → ℤ_[p] := fun i => if i = last then 1 else 0
    let y : Fin n → ℤ_[p] := fun j => if j = first then 1 else 0
    have ha : lieAction t A (x,0) ∈ standardImages p n t :=
      AddSubgroup.subset_closure ⟨A,(x,0),hA,rfl⟩
    have hb : lieAction t B (0,y) ∈ standardImages p n t :=
      AddSubgroup.subset_closure ⟨B,(0,y),hB,rfl⟩
    have eq : lieAction t A (x,0) + lieAction t B (0,y) =
        (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last,
         fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) B first j) := by
      apply Prod.ext <;> funext i <;> simp [lieAction,x,y,mul_ite]
    rw [← eq]
    exact AddSubgroup.add_mem _ ha hb

/-- Prescribing a word for the two local lattices. The same three indices
work simultaneously for all allowed depths and all levels. -/
theorem realize_word (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) :
    ∃ (u n : ℕ) (first last middle : Fin n),
      Nat.Coprime u n ∧ 0 < u ∧ u < n ∧ Odd n ∧ 3 ≤ n ∧
      block w 0 q * n = (2 ^ q - 1) * u ∧
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      ∀ r : ℕ, n ≤ r → r % n = u → ∀ h : ℕ,
        Nat.Coprime (r*2^h) n ∧
        (standardImages p n (r*2^h)).index = p ^ (2*r*2^h) ∧
        (lieImages p (r*2^h) first last middle).relIndex
          ((planeMap first last middle).range.comap (residueReduction p n)) =
          p ^ (2*r*2^h - (2*n-2) + w h) := by
  obtain ⟨u,n,cop,hu,hun,frac⟩ := reduced_word bits period hq changes
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  refine ⟨u,n,⟨0,by omega⟩,⟨n-1,by omega⟩,⟨(n+1)/2-1,by omega⟩,
    cop,hu,hun,odd,hn,frac,rfl,rfl,rfl,?_⟩
  intro r large hr h
  obtain ⟨first,last,middle,hf,hl,hm,idx⟩ :=
    lie_word_all p bits period hq cop hu hun hr frac large
  rw [show (⟨0,by omega⟩ : Fin n) = first from Fin.ext hf.symm,
    show (⟨n-1,by omega⟩ : Fin n) = last from Fin.ext hl.symm,
    show (⟨(n+1)/2-1,by omega⟩ : Fin n) = middle from Fin.ext hm.symm]
  have hs := (orbit bits period hq odd hu hun hr frac h).1
  rw [standardImages_eq p n _ hn hs]
  exact ⟨depth_coprime odd cop hr h,idx h⟩

end Q473Plus.Exact.Words
