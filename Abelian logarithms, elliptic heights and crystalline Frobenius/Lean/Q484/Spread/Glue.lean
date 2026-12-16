import Q484.Spread.GluePair

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Spread.CoverModel
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra E K]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {U : X.OpenCover} (C : CoverModel f U E)

theorem compose_exists {T : Scheme.{0}} {i j k : U.I₀}
    (a : T ⟶ C.overlap i j) (b : T ⟶ C.overlap i k)
    (h : a ≫ C.first i j = b ≫ C.first i k) :
    ∃ z : T ⟶ C.overlap j k,
      z ≫ C.first j k = a ≫ C.second i j ∧ z ≫ C.second j k = b ≫ C.second i k := by
  let p := pullback.fst (C.proj i) (a ≫ C.first i j)
  let q := pullback.snd (C.proj i) (a ≫ C.first i j)
  have ha : p ≫ C.proj i = (q ≫ a) ≫ C.first i j := by
    rw [Category.assoc]
    exact pullback.condition
  have hb : p ≫ C.proj i = (q ≫ b) ≫ C.first i k := by
    rw [ha, Category.assoc, Category.assoc]
    exact congrArg (fun t => q ≫ t) h
  let u := (C.first_square i j).lift p (q ≫ a) ha
  let v := (C.first_square i k).lift p (q ≫ b) hb
  refine C.lift_pair _ _ q (u ≫ pullback.snd _ _) (v ≫ pullback.snd _ _) ?_ ?_ ?_
  · unfold u
    rw [Category.assoc, ← C.proj_second, ← Category.assoc, IsPullback.lift_snd, Category.assoc]
  · unfold v
    rw [Category.assoc, ← C.proj_second, ← Category.assoc, IsPullback.lift_snd, Category.assoc]
  · unfold u v
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]

abbrev triple (i j k : U.I₀) := pullback (C.first i j) (C.first i k)
abbrev left (i j k : U.I₀) := pullback.fst (C.first i j) (C.first i k)
abbrev right (i j k : U.I₀) := pullback.snd (C.first i j) (C.first i k)

def across (i j k : U.I₀) : C.triple i j k ⟶ C.overlap j k :=
  (C.compose_exists (C.left i j k) (C.right i j k) pullback.condition).choose

@[reassoc] theorem across_first (i j k : U.I₀) :
    C.across i j k ≫ C.first j k = C.left i j k ≫ C.second i j :=
  (C.compose_exists (C.left i j k) (C.right i j k) pullback.condition).choose_spec.1

@[reassoc] theorem across_second (i j k : U.I₀) :
    C.across i j k ≫ C.second j k = C.right i j k ≫ C.second i k :=
  (C.compose_exists (C.left i j k) (C.right i j k) pullback.condition).choose_spec.2

def rotate (i j k : U.I₀) : C.triple i j k ⟶ C.triple j k i :=
  pullback.lift (C.across i j k) (C.left i j k ≫ C.transition i j)
    (by rw [Category.assoc, C.transition_first, C.across_first])

@[reassoc] theorem rotate_right (i j k : U.I₀) :
    C.rotate i j k ≫ C.right j k i = C.left i j k ≫ C.transition i j :=
  pullback.lift_snd _ _ _

@[reassoc] theorem rotate_left (i j k : U.I₀) :
    C.rotate i j k ≫ C.left j k i = C.across i j k :=
  pullback.lift_fst _ _ _

theorem rotate_cocycle (i j k : U.I₀) :
    C.rotate i j k ≫ C.rotate j k i ≫ C.rotate k i j = 𝟙 _ := by
  rw [← cancel_mono (C.left i j k), ← cancel_mono (C.first i j),
    Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
    C.rotate_left_assoc, C.across_first, C.rotate_left_assoc, C.across_second,
    C.rotate_right_assoc, C.transition_second]

def glue : Scheme.GlueData.{0} where
  J := U.I₀
  U := C.patch
  V := fun p => C.overlap p.1 p.2
  f := C.first
  f_id := C.first_diag
  t := C.transition
  t_id := C.transition_id
  t' := C.rotate
  t_fac := C.rotate_right
  cocycle := C.rotate_cocycle
  f_open := C.first_open

end
end Q484.Spread.CoverModel
