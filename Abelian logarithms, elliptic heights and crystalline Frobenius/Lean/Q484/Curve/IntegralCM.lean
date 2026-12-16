import Q484.Curve.AbsoluteFive
import Q484.Curve.GaussianCoefficients
import Q484.Curve.GeometricTrace

namespace Q484.Curve
noncomputable section

private abbrev Qbar := AlgebraicClosure ℚ
variable {P E : Type*} [AddCommGroup P] [Ring E]

def tracePair (j k : Fin 5) (x : P) : geometricTrace P :=
  ⟨fun i => (if j = i then x else 0) - (if k = i then x else 0), by
    change (∑ i : Fin 5, ((if j = i then x else 0) - (if k = i then x else 0))) = 0
    simp [Finset.sum_sub_distrib]⟩

theorem tracePair_apply (i j k : Fin 5) (x : P) :
    (tracePair j k x).val i = (if j = i then x else 0) - (if k = i then x else 0) := rfl

private theorem pair_sub (j k : Fin 5) (x : P) :
    tracePair j k x = tracePair j 0 x - tracePair k 0 x := by
  apply Subtype.ext
  funext i
  change _ = (tracePair j 0 x).val i - (tracePair k 0 x).val i
  rw [tracePair_apply,tracePair_apply,tracePair_apply]
  abel

private theorem pair_sum (x : geometricTrace P) : ∑ j, tracePair j 0 (x.val j) = x := by
  apply Subtype.ext
  change (geometricTrace P).subtype (∑ j, tracePair j 0 (x.val j)) = x.val
  rw [map_sum]
  funext i
  have hx : ∑ j, x.val j = 0 := x.property
  simp only [Finset.sum_apply,AddSubgroup.subtype_apply,tracePair_apply,Finset.sum_sub_distrib]
  by_cases h : (0 : Fin 5) = i <;> simp [h,hx]

private theorem pair_gal (g : P →+ P) (p : Equiv.Perm (Fin 5)) (j k : Fin 5) (x : P) :
    traceAction g p.symm (tracePair j k x) = tracePair (p j) (p k) (g x) := by
  apply Subtype.ext
  funext i
  obtain ⟨i,rfl⟩ := p.surjective i
  change g ((tracePair j k x).val (p.symm (p i))) = _
  simp [tracePair_apply,apply_ite g]

private theorem coeff_unique (I : P →+ P) (sq : ∀ x, I (I x) = -x)
    (free : ∀ n : ℤ, (∀ x : P, n • x = 0) → n = 0) {a b c d : ℤ}
    (h : ∀ x : P, a • x + b • I x = c • x + d • I x) : a = c ∧ b = d := by
  have hz (x : P) : (a-c) • x + (b-d) • I x = 0 := by
    rw [sub_smul,sub_smul]
    calc
      _ = (a • x + b • I x) - (c • x + d • I x) := by abel
      _ = 0 := sub_eq_zero.mpr (h x)
  have hn : (a-c)*(a-c) + (b-d)*(b-d) = 0 := by
    apply free
    intro x
    have he := hz (I x)
    rw [sq,smul_neg] at he
    rw [add_smul,mul_smul,mul_smul]
    have u := congrArg (fun y : P => (a-c) • y) (hz x)
    have v := congrArg (fun y : P => (b-d) • y) he
    simp only [smul_add,smul_neg,smul_zero] at u v
    rw [smul_comm (b-d) (a-c)] at v
    calc
      _ = ((a-c) • (a-c) • x + (a-c) • (b-d) • I x) -
          ((a-c) • (b-d) • I x + -((b-d) • (b-d) • x)) := by abel
      _ = 0 := by rw [u,v,sub_zero]
  constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]

private def pairRat (j k : Fin 5) : sumZeroFive :=
  ⟨fun i => (if j = i then (1 : ℚ) else 0) - (if k = i then 1 else 0), by
    change (∑ i : Fin 5, ((if j = i then (1 : ℚ) else 0) - (if k = i then 1 else 0))) = 0
    simp [Finset.sum_sub_distrib]⟩

private theorem pairRat_sum (x : sumZeroFive) (k : Fin 5) :
    ∑ j, x.val j • pairRat j k = x := by
  have hx : ∑ j, x.val j = 0 := x.property
  apply Subtype.ext
  change sumZeroFive.subtype (∑ j, x.val j • pairRat j k) = x.val
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply,map_smul,Submodule.subtype_apply,Pi.smul_apply,smul_eq_mul,
    pairRat,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp [hx,mul_ite]

private def coeffEnd (a : Fin 5 → Fin 5 → ℤ) (ha : ∀ j, ∑ i, a i j = 0) :
    Module.End ℚ sumZeroFive where
  toFun x := ⟨fun i => ∑ j, x.val j * a i j, by
    change (∑ i, ∑ j, x.val j * (a i j : ℚ)) = 0
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,← Int.cast_sum,ha]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change (∑ j, (x.val j + y.val j) * (a i j : ℚ)) = (∑ j, x.val j * (a i j : ℚ)) + ∑ j, y.val j * (a i j : ℚ)
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' t x := by
    apply Subtype.ext
    funext i
    change (∑ j, (t * x.val j) * (a i j : ℚ)) = t * ∑ j, x.val j * (a i j : ℚ)
    simp [Finset.mul_sum,mul_assoc]

private theorem coeffEnd_pair (a : Fin 5 → Fin 5 → ℤ) (ha : ∀ j, ∑ i, a i j = 0)
    (i j k : Fin 5) :
    (coeffEnd a ha (pairRat j k)).val i = ((a i j - a i k : ℤ) : ℚ) := by
  simp [coeffEnd,pairRat,sub_mul,ite_mul,Finset.sum_sub_distrib]

private theorem end_ext_pair {f g : Module.End ℚ sumZeroFive}
    (h : ∀ i j, (f (pairRat j 0)).val i = (g (pairRat j 0)).val i) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← pairRat_sum x 0,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul]
  exact congrArg (x.val j • ·) (Subtype.ext (funext fun i => h i j))

private theorem gal_extend (f g : Module.End ℚ sumZeroFive) (σ : Qbar ≃ₐ[ℚ] Qbar)
    (h : ∀ i j,
      ((f (pairRat (absoluteFive σ j) (absoluteFive σ 0))).val (absoluteFive σ i) : Qbar) +
      (g (pairRat (absoluteFive σ j) (absoluteFive σ 0))).val (absoluteFive σ i) * algebraicI =
      σ (((f (pairRat j 0)).val i : Qbar) + (g (pairRat j 0)).val i * algebraicI))
    (x y : sumZeroFive) (he : ∀ i, y.val (absoluteFive σ i) = x.val i) (i : Fin 5) :
    ((f y).val (absoluteFive σ i) : Qbar) + (g y).val (absoluteFive σ i) * algebraicI =
      σ (((f x).val i : Qbar) + (g x).val i * algebraicI) := by
  have expand (a b : sumZeroFive) (k l : Fin 5) (p : Equiv.Perm (Fin 5))
      (hp : ∀ j, a.val (p j) = b.val j) :
      ((f a).val l : Qbar) + (g a).val l * algebraicI =
      ∑ j, (b.val j : Qbar) * (((f (pairRat (p j) k)).val l : Qbar) +
        (g (pairRat (p j) k)).val l * algebraicI) := by
    have aux (F : Module.End ℚ sumZeroFive) :
        (F a).val l = ∑ j, b.val j * (F (pairRat (p j) k)).val l := by
      conv_lhs => rw [← pairRat_sum a k,map_sum]
      change sumZeroFive.subtype (∑ j, F (a.val j • pairRat j k)) l = _
      rw [map_sum,Finset.sum_apply,← Equiv.sum_comp p]
      simp [map_smul,hp]
    rw [aux f,aux g]
    simp [Rat.cast_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
  rw [expand y x (absoluteFive σ 0) (absoluteFive σ i) (absoluteFive σ) he,expand x x 0 i (Equiv.refl _) (fun _ => rfl),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_ratCast,h,Equiv.refl_apply]

set_option maxHeartbeats 1800000 in
theorem integralCM (I : P →+ P) (sq : ∀ x, I (I x) = -x)
    (free : ∀ n : ℤ, (∀ x : P, n • x = 0) → n = 0)
    (act : E →+ AddMonoid.End (geometricTrace P)) (inj : Function.Injective act)
    (one : ∀ x, act 1 x = x)
    (cm : ∀ (e : E) (i j : Fin 5), ∃ a b : ℤ, ∀ x : P,
      (act e (tracePair j 0 x)).val i = a • x + b • I x)
    (g : (Qbar ≃ₐ[ℚ] Qbar) → P →+ P) (sur : ∀ σ, Function.Surjective (g σ))
    (pos : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, σ algebraicI = algebraicI → ∀ x, g σ (I x) = I (g σ x))
    (neg : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, σ algebraicI = -algebraicI → ∀ x, g σ (I x) = -I (g σ x))
    (comm : ∀ e σ x, act e (traceAction (g σ) (absoluteFive σ).symm x) =
      traceAction (g σ) (absoluteFive σ).symm (act e x)) :
    ∃ r : E →+ (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive),
      Function.Injective r ∧ r 1 = (1,0) ∧
      ∀ (e : E) (σ : Qbar ≃ₐ[ℚ] Qbar) (x y : sumZeroFive),
        (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
        (((r e).1 y).val (absoluteFive σ i) : Qbar) +
          ((r e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((r e).1 x).val i : Qbar) + ((r e).2 x).val i * algebraicI) := by
  choose a b hab using cm
  have col (e : E) (j : Fin 5) : (∑ i, a e i j) = 0 ∧ (∑ i, b e i j) = 0 := by
    apply coeff_unique I sq free
    intro x
    have h : ∑ i, (act e (tracePair j 0 x)).val i = 0 := (act e (tracePair j 0 x)).property
    simp only [hab,Finset.sum_add_distrib,← Finset.sum_smul] at h
    simpa only [zero_smul,add_zero] using h
  let R (e : E) := (coeffEnd (a e) (fun j => (col e j).1),
    coeffEnd (b e) (fun j => (col e j).2))
  have hpair (e : E) (i j k : Fin 5) (x : P) :
      (act e (tracePair j k x)).val i = (a e i j - a e i k) • x + (b e i j - b e i k) • I x := by
    rw [pair_sub,map_sub]
    change (act e (tracePair j 0 x)).val i - (act e (tracePair k 0 x)).val i = _
    rw [hab,hab,sub_smul,sub_smul]
    abel
  have hR (e : E) (i j : Fin 5) :
      ((R e).1 (pairRat j 0)).val i = (a e i j : ℚ) ∧
      ((R e).2 (pairRat j 0)).val i = (b e i j : ℚ) := by
    have hh := coeff_unique I sq free (fun x => (hpair e i j 0 x).symm.trans (hab e i j x))
    simp only [R,coeffEnd_pair,hh.1,hh.2,and_self]
  have hadd (e f : E) : R (e+f) = R e + R f := by
    have ha (i j : Fin 5) : a (e+f) i j = a e i j + a f i j ∧
        b (e+f) i j = b e i j + b f i j := by
      apply coeff_unique I sq free
      intro x
      rw [← hab,map_add]
      change (act e (tracePair j 0 x)).val i + (act f (tracePair j 0 x)).val i = _
      rw [hab,hab,add_smul,add_smul]
      abel
    apply Prod.ext
    · apply end_ext_pair
      intro i j
      change _ = ((R e).1 (pairRat j 0)).val i + ((R f).1 (pairRat j 0)).val i
      rw [(hR _ i j).1,(hR _ i j).1,(hR _ i j).1,(ha i j).1,Int.cast_add]
    · apply end_ext_pair
      intro i j
      change _ = ((R e).2 (pairRat j 0)).val i + ((R f).2 (pairRat j 0)).val i
      rw [(hR _ i j).2,(hR _ i j).2,(hR _ i j).2,(ha i j).2,Int.cast_add]
  let r : E →+ (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive) :=
    { toFun := R
      map_add' := hadd
      map_zero' := by
        have hz := hadd 0 0
        rw [add_zero] at hz
        apply Prod.ext
        · apply end_ext_pair
          intro i j
          have hh := congrArg (fun z : Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive =>
            (z.1 (pairRat j 0)).val i) hz
          change ((R 0).1 (pairRat j 0)).val i = ((R 0).1 (pairRat j 0)).val i +
            ((R 0).1 (pairRat j 0)).val i at hh
          change ((R 0).1 (pairRat j 0)).val i = 0
          linarith
        · apply end_ext_pair
          intro i j
          have hh := congrArg (fun z : Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive =>
            (z.2 (pairRat j 0)).val i) hz
          change ((R 0).2 (pairRat j 0)).val i = ((R 0).2 (pairRat j 0)).val i +
            ((R 0).2 (pairRat j 0)).val i at hh
          change ((R 0).2 (pairRat j 0)).val i = 0
          linarith }
  refine ⟨r,?_,?_,?_⟩
  · intro e f h
    change R e = R f at h
    apply inj
    apply AddMonoidHom.ext
    intro x
    rw [← pair_sum x]
    refine (map_sum (act e) (fun j => tracePair j 0 (x.val j)) Finset.univ).trans
      (Eq.trans ?_ (map_sum (act f) (fun j => tracePair j 0 (x.val j)) Finset.univ).symm)
    apply Finset.sum_congr rfl
    intro j _
    apply Subtype.ext
    funext i
    have ha : a e i j = a f i j := by
      apply Int.cast_injective (α := ℚ)
      rw [← (hR e i j).1,← (hR f i j).1,h]
    have hb : b e i j = b f i j := by
      apply Int.cast_injective (α := ℚ)
      rw [← (hR e i j).2,← (hR f i j).2,h]
    rw [hab,hab,ha,hb]
  · have hu (i j : Fin 5) :
        a 1 i j = (if j = i then 1 else 0) - (if (0 : Fin 5) = i then 1 else 0) ∧
        b 1 i j = 0 := by
      apply coeff_unique I sq free
      intro x
      rw [← hab,one,tracePair_apply,sub_smul]
      simp [ite_smul]
    change R 1 = _
    apply Prod.ext
    · apply end_ext_pair
      intro i j
      rw [(hR 1 i j).1,(hu i j).1]
      change _ = (pairRat j 0).val i
      simp [pairRat]
    · apply end_ext_pair
      intro i j
      rw [(hR 1 i j).2,(hu i j).2,Int.cast_zero]
      rfl
  · intro e σ x y he i
    apply gal_extend (R e).1 (R e).2 σ _ x y he i
    intro l j
    let p := absoluteFive σ
    have hh (z : P) :
        (a e (p l) (p j) - a e (p l) (p 0)) • g σ z +
        (b e (p l) (p j) - b e (p l) (p 0)) • I (g σ z) =
        a e l j • g σ z + b e l j • g σ (I z) := by
      rw [← hpair,← pair_gal,comm]
      change g σ ((act e (tracePair j 0 z)).val (p.symm (p l))) = _
      rw [p.symm_apply_apply,hab,map_add,map_zsmul,map_zsmul]
    rw [(hR e l j).1,(hR e l j).2,map_add,map_mul,map_ratCast,map_ratCast]
    simp only [R,coeffEnd_pair]
    rcases algebraicI_sign σ with hs | hs
    · have h := coeff_unique I sq free (a := a e (p l) (p j) - a e (p l) (p 0))
        (b := b e (p l) (p j) - b e (p l) (p 0)) (c := a e l j) (d := b e l j) (by
          intro w
          obtain ⟨z,rfl⟩ := sur σ w
          rw [hh,pos σ hs])
      rw [hs,show absoluteFive σ = p from rfl,h.1,h.2]
    · have h := coeff_unique I sq free (a := a e (p l) (p j) - a e (p l) (p 0))
        (b := b e (p l) (p j) - b e (p l) (p 0)) (c := a e l j) (d := -b e l j) (by
          intro w
          obtain ⟨z,rfl⟩ := sur σ w
          rw [hh,neg σ hs,smul_neg,neg_smul])
      rw [hs,show absoluteFive σ = p from rfl,h.1,h.2,Int.cast_neg,Rat.cast_neg,neg_mul,mul_neg]

#print axioms integralCM

end
end Q484.Curve

