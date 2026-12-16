import Q473Plus.Exact.RealizationPadic

namespace Q473Plus.Exact.Words

noncomputable section

variable (p n t : ℕ) [Fact p.Prime]

def scaleEquiv :
    ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) ≃+ (coordinateScale p n t).range where
  toEquiv := Equiv.ofInjective (coordinateScale p n t) (scale_injective p n t)
  map_add' x y := Subtype.ext (map_add (coordinateScale p n t) x y)

def normalizedReduction : (coordinateScale p n t).range →+
    ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
  (residueReduction p n).comp
    (scaleEquiv p n t).symm.toAddMonoidHom

theorem normalized_surjective : Function.Surjective (normalizedReduction p n t) :=
  (residueReduction_surjective p n).comp
    (scaleEquiv p n t).symm.surjective

theorem normalized_apply (x : (coordinateScale p n t).range) :
    ∃ z, coordinateScale p n t z = x.val ∧
      residueReduction p n z = normalizedReduction p n t x := by
  let e := scaleEquiv p n t
  exact ⟨e.symm x, congrArg Subtype.val (e.apply_symm_apply x), rfl⟩

theorem residue_deep (hn : 0 < n) (ht : n ≤ t) :
    ∀ x ∈ (coordinateScale p n t).range, residueReduction p n x = 0 := by
  rintro _ ⟨z,rfl⟩
  have hd : 0 < t / n := Nat.div_pos ht hn
  have hr (i : Fin n) : rowDepth (t/n) n (t%n) i.val ≠ 0 := by unfold rowDepth; omega
  have hc (j : Fin n) : colDepth (t/n) (t%n) j.val ≠ 0 := by unfold colDepth; omega
  apply Prod.ext
  · funext i
    simp [residueReduction,coordinateScale,hr i]
  · funext j
    simp [residueReduction,coordinateScale,hc j]

theorem standard_scale_index (hn : 0 < n) :
    (coordinateScale p n t).range.index = p ^ (2*t) := by
  rw [scale_range, standard_index p n t hn]

theorem local_word_index {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ)
    (ht : n ≤ r * 2 ^ h) :
    ∃ (first last middle : Fin n) (J : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))),
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      J ≤ (coordinateScale p n (r * 2 ^ h)).range ∧
      (∀ x : (coordinateScale p n (r * 2 ^ h)).range, x.val ∈ J ↔
        integralImage PadicInt.toZMod (p : ℤ_[p]) ((r * 2 ^ h) / n) ((r * 2 ^ h) % n)
          first last middle (normalizedReduction p n (r * 2 ^ h) x)) ∧
      J.relIndex ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*(r*2^h) - (2*n-2) + w h) := by
  have sur : Function.Surjective (PadicInt.toZMod (p := p)) :=
    fun x => ⟨(x.val : ℤ_[p]), by simp⟩
  obtain ⟨first,last,middle,H,hf,hl,hm,mem,card⟩ :=
    integral_word PadicInt.toZMod sur (p : ℤ_[p]) (by simp) (NeZero.ne _)
      bits period hq cop hu hun hr frac h
  let D := (coordinateScale p n (r * 2 ^ h)).range
  let S := H.comap (normalizedReduction p n (r * 2 ^ h))
  let J := S.map D.subtype
  have he (x : D) : x.val ∈ J ↔ x ∈ S := by
    constructor
    · rintro ⟨y,hy,eq⟩
      exact (show y = x from Subtype.ext eq) ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have hD : J ≤ D := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have hn := (denominator hq hu hun cop frac).2
  have ne : middle ≠ last := by
    intro e
    rw [e] at hm
    omega
  refine ⟨first,last,middle,J,hf,hl,hm,hD,fun x => (he x).trans (mem _),?_⟩
  apply twisted_index _ hD p (r*2^h) (w h) (Fact.out : p.Prime).pos ht _
    (standard_scale_index p n _ (by omega))
  · have eq : J.addSubgroupOf D = S := by ext x; exact he x
    change (J.addSubgroupOf D).index = _
    rw [eq,show S.index = H.index from pullback_index _ (normalized_surjective p n _) H]
    rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at card
    exact card
  · intro x hx
    change residueReduction p n x ∈ (planeMap first last middle).range
    rw [residue_deep p n _ (by omega) ht x (hD hx)]
    exact AddSubgroup.zero_mem _
  · rw [pullback_index _ (residueReduction_surjective p n), plane_index _ first last middle ne,
      Nat.card_eq_fintype_card, ZMod.card]

end
end Q473Plus.Exact.Words
