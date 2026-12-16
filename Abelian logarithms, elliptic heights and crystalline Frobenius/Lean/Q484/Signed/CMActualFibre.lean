import Q484.Signed.CMBlockFill
import Q484.Signed.SigmaBernardiNonzero
import Q484.Crystal.Chord

namespace Q484.Signed
open Q484.Height Q484.Crystal
open scoped Classical

noncomputable def cmFibreS {K : Type} [Field K] (E : WeierstrassCurve K)
    (P : E.toAffine.Point) : K :=
  -(affineCoords E.toAffine P false + E.a₂ / 3) / affineCoords E.toAffine P true

theorem cm_fibre_s_mem {K : Type} [Field K] (E : WeierstrassCurve K)
    (F : Subfield K) (ha : E.a₂ ∈ F) (P : E.toAffine.Point)
    (hxy : ∀ b, affineCoords E.toAffine P b ∈ F) : cmFibreS E P ∈ F := by
  have h3 : (3 : K) ∈ F := by
    simp
  exact F.div_mem (F.neg_mem (F.add_mem (hxy false) (F.div_mem ha h3))) (hxy true)

theorem cm_fibre_sum_mem {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (F : Subfield K) (ha : E.a₂ ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (P Q : E.toAffine.Point)
    (hp : ∀ b, affineCoords E.toAffine P b ∈ F)
    (hq : ∀ b, affineCoords E.toAffine Q b ∈ F)
    (hx : affineCoords E.toAffine P false ≠ affineCoords E.toAffine Q false) :
    ∀ b, affineCoords E.toAffine (P + Q) b ∈ F := by
  cases P with
  | zero =>
    change ∀ b, affineCoords E.toAffine (0 + Q) b ∈ F
    rw [zero_add]
    exact hq
  | some x y hn =>
    cases Q with
    | zero =>
      change ∀ b, affineCoords E.toAffine (WeierstrassCurve.Affine.Point.some x y hn + 0) b ∈ F
      rw [add_zero]
      exact hp
    | some u v hm =>
      have nx : x ≠ u := hx
      have mx : x ∈ F := hp false
      have my : y ∈ F := hp true
      have mu : u ∈ F := hq false
      have mv : v ∈ F := hq true
      obtain ⟨r,s,hr,eq,ex,ey⟩ := chord_sum_affine hn hm nx
      rw [show E.toAffine.a₁ = 0 from h1,zero_mul,zero_mul,add_zero] at ex
      rw [show E.toAffine.a₁ = 0 from h1,show E.toAffine.a₃ = 0 from h3,
        zero_mul,add_zero,add_zero] at ey
      have mr : r ∈ F := by
        have mem := F.div_mem (F.pow_mem (F.sub_mem my mv) 2) (F.pow_mem (F.sub_mem mx mu) 2)
        rw [← (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr nx))).mpr ex] at mem
        simpa using F.sub_mem (F.sub_mem (F.sub_mem mem mu) mx) ha
      have ms : s ∈ F := by
        have mem := F.div_mem (F.mul_mem (F.sub_mem my mv) (F.sub_mem mx mr)) (F.sub_mem mx mu)
        rw [← (eq_div_iff (sub_ne_zero.mpr nx)).mpr ey] at mem
        simpa using F.sub_mem mem my
      rw [eq]
      rintro (_|_)
      · exact mr
      · exact ms

set_option maxHeartbeats 1500000 in
theorem cm_actual_fibre {I K : Type} [Field K] [DecidableEq K] {ι A : I → Type}
    [LinearOrder (Σ i, ι i)] [∀ i, AddCommGroup (A i)]
    (E : WeierstrassCurve K) (F : Subfield K) (ha : E.a₂ ∈ F)
    (P : (Σ i, ι i) → E.toAffine.Point)
    (v : ∀ i, ι i → A i) (d : ∀ i, A i → F)
    (hd : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b → d i w ≠ 0)
    (hxy : ∀ a b, affineCoords E.toAffine (P a) b ∈ F)
    (hs : ∀ a, cmFibreS E (P a) ≠ 0)
    (hxySum : ∀ a b : Σ i, ι i, a.1 ≠ b.1 →
      ∀ c, affineCoords E.toAffine (P a + P b) c ∈ F)
    (hsSum : ∀ a b : Σ i, ι i, a.1 ≠ b.1 → cmFibreS E (P a + P b) ≠ 0) :
    ∃ S : (Σ i, ι i) → Fˣ, ∃ D y : PairIndex (Σ i, ι i) → Fˣ,
      (∀ a, ((S a : F) : K) = cmFibreS E (P a)) ∧
      (∀ i (a b : ι i), (D ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,b⟩)) : F) =
        d i (v i a + v i b)) ∧
      (∀ e, e.val.1.1 ≠ e.val.2.1 → ((D e : F) : K) = cmFibreS E (P e.val.1 + P e.val.2)) ∧
      ∀ e, ((y e : F) : K) = cmFibreS E (P e.val.2) * ((D e : F) : K) /
        ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K)) := by
  let unit (x : K) (h : x ∈ F) (hx : x ≠ 0) : Fˣ :=
    Units.mk0 (⟨x,h⟩ : F) (fun he => hx (congrArg (fun a : F => (a : K)) he))
  let S := fun a => unit _ (cm_fibre_s_mem E F ha (P a) (hxy a)) (hs a)
  let mix := fun e : PairIndex (Σ i, ι i) =>
    if h : e.val.1.1 ≠ e.val.2.1 then
      unit _ (cm_fibre_s_mem E F ha _ (hxySum e.val.1 e.val.2 h)) (hsSum e.val.1 e.val.2 h)
    else 1
  let same := fun i a b => Units.mk0 (d i (v i a + v i b)) (hd i a b _ (Or.inr (Or.inr rfl)))
  have symm : ∀ i a b, same i a b = same i b a := by
    intro i a b
    apply Units.ext
    change d i (v i a + v i b) = d i (v i b + v i a)
    rw [add_comm]
  obtain ⟨D,inside,outside⟩ := cm_block_fill ι same symm mix
  let base := fun a : Σ i, ι i => Units.mk0 (d a.1 (v a.1 a.2)) (hd _ a.2 a.2 _ (Or.inl rfl))
  let y := fun e : PairIndex (Σ i, ι i) => S e.val.2 * D e / (base e.val.1 * base e.val.2)
  refine ⟨S,D,y,fun _ => rfl,?_,?_,?_⟩
  · intro i a b
    rw [inside]
    rfl
  · intro e h
    rw [outside e h]
    simp only [mix,dite_eq_left h]
    rfl
  · intro e
    simp only [y,Units.val_div_eq_div_val,Units.val_mul]
    change F.subtype ((S e.val.2 : F) * (D e : F) /
      ((base e.val.1 : F) * (base e.val.2 : F))) = _
    rw [map_div₀,map_mul,map_mul]
    rfl

local instance bernardiFibreDataPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem cm_fibre_den_nonzero {I : Type} {ι : I → Type}
    {W : I → WeierstrassCurve.Affine ℤ} {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    {F : Subfield K} {E' : WeierstrassCurve K}
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    {D : ∀ i, SigmaBernardiData (W i) p K F E'}
    {g : Kˣ →* Multiplicative K} {h1' : E'.a₁ = 0} {h3' : E'.a₃ = 0}
    (R : ∀ i, SigmaBernardiResult (D i) g h1' h3')
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (m : ℕ) (d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F)
    (good : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      (R i).good (m • w) (d i w)) :
    ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b → d i w ≠ 0 := by
  intro i a b w hw he
  apply (R i).den_ne _ _ (good i a b w hw)
  rw [he]
  rfl

end Q484.Signed
