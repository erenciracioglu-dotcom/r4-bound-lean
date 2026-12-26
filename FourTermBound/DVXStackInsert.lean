module

public import FourTermBound.DVXWindowRound
public import FourTermBound.DVInsertFamily
public import FourTermBound.DVExpandedBounds
public import FourTermBound.DVInsertAffine

@[expose] public section

/-!
# The stacked inserted map of a window

Written by Claude (step C5 for `SampleContacts`; DS section 3: "h_0(v,z) =
J_0(Q(ev_z D v + c(z))). Here ev_z leaves the horizontal coordinates
unchanged and evaluates an affine polynomial in z in each central
coordinate. Thus D is a real matrix of slopes with one copy of the
horizontal rows and 1 + dim z copies of the central rows"). The stacked
variable lives in `Vec (d + k * (m' + 1))`: one copy of the `d` horizontal
coordinates and `m' + 1` copies of the `k` central ones. `evStack z` keeps
the horizontal coordinates and, in each central coordinate, adds the first
copy and `z t` times the copy `t + 1`. As DS section 4 notes, the
horizontal coordinates must not be stacked, so that the horizontal result
of an evaluation stays affine. The inserted map at a frozen value `z` is
the standard one after `evStack z` (`stackInsertion`); it is isotropic,
compatible with the fixed orbit, integral, and its size grows by the factor
`1 + sum |z t|`. `stackVar` is the stacked variable whose evaluation is the
inserted variable of `top_window_round`, and `top_window_formula` writes
the class of the orbit of the sample in the form used by
`Signal.Coordinates`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {n m m' d k : ℕ} {H₀ : AddSubgroup (Vec k)}

/-- The coefficients of the evaluation: one, then the frozen variables. -/
def stackInt (z : Pt m') : Fin (m' + 1) → ℤ := Fin.cons 1 z

lemma stackInt_abs (z : Pt m') :
    ∑ t, |(stackInt z t : ℝ)| = 1 + ∑ t, |(z t : ℝ)| := by
  rw [Fin.sum_univ_succ]
  simp only [stackInt,Fin.cons_zero,Fin.cons_succ,Int.cast_one,abs_one]

/-- Evaluation of a stacked vector at the frozen variables. -/
def evStack (z : Pt m') : Vec (d + k * (m' + 1)) →ₗ[ℝ] Vec (d + k) where
  toFun u := Fin.append (fun i : Fin d => u (Fin.castAdd (k * (m' + 1)) i))
    (fun i : Fin k => ∑ t, (stackInt z t : ℝ) * u (Fin.natAdd d (finProdFinEquiv (i,t))))
  map_add' u w := by
    funext x
    cases x using Fin.addCases with
    | left i => simp only [Fin.append_left,Pi.add_apply]
    | right i =>
      simp only [Fin.append_right,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    funext x
    cases x using Fin.addCases with
    | left i => simp only [Fin.append_left,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    | right i =>
      simp only [Fin.append_right,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring

lemma evStack_left (z : Pt m') (u : Vec (d + k * (m' + 1))) (i : Fin d) :
    evStack z u (Fin.castAdd k i) = u (Fin.castAdd (k * (m' + 1)) i) := by
  show Fin.append (fun i : Fin d => u (Fin.castAdd (k * (m' + 1)) i))
    (fun i : Fin k => ∑ t, (stackInt z t : ℝ) * u (Fin.natAdd d (finProdFinEquiv (i,t))))
      (Fin.castAdd k i) = _
  rw [Fin.append_left]

lemma evStack_right (z : Pt m') (u : Vec (d + k * (m' + 1))) (i : Fin k) :
    evStack z u (Fin.natAdd d i) =
      ∑ t, (stackInt z t : ℝ) * u (Fin.natAdd d (finProdFinEquiv (i,t))) := by
  show Fin.append (fun i : Fin d => u (Fin.castAdd (k * (m' + 1)) i))
    (fun i : Fin k => ∑ t, (stackInt z t : ℝ) * u (Fin.natAdd d (finProdFinEquiv (i,t))))
      (Fin.natAdd d i) = _
  rw [Fin.append_right]

lemma evStack_bound (z : Pt m') (u : Vec (d + k * (m' + 1))) {t : ℝ}
    (hu : FourTerm.Bounded u t) :
    FourTerm.Bounded (evStack z u) ((1 + ∑ s, |(z s : ℝ)|) * t) := by
  have hc : (1:ℝ) ≤ 1 + ∑ s, |(z s : ℝ)| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => abs_nonneg _)
  intro x
  cases x using Fin.addCases with
  | left i =>
    rw [evStack_left]
    have h1 := hu (Fin.castAdd (k * (m' + 1)) i)
    exact h1.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h1) hc)
  | right i =>
    rw [evStack_right,← stackInt_abs,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)

/-- The evaluation on integer vectors. -/
def evInt (z : Pt m') (p : Pt (d + k * (m' + 1))) : Pt (d + k) :=
  Fin.append (fun i : Fin d => p (Fin.castAdd (k * (m' + 1)) i))
    (fun i : Fin k => ∑ t, stackInt z t * p (Fin.natAdd d (finProdFinEquiv (i,t))))

lemma evStack_int (z : Pt m') (p : Pt (d + k * (m' + 1))) :
    evStack z (asReal p) = asReal (evInt z p) := by
  funext x
  cases x using Fin.addCases with
  | left i =>
    rw [evStack_left]
    simp only [asReal,evInt,Fin.append_left]
  | right i =>
    rw [evStack_right]
    simp only [asReal,evInt,Fin.append_right,Int.cast_sum,Int.cast_mul]

/-- A stacked vector from its horizontal part and its central copies. -/
def stackOf (h : Vec d) (c : Fin (m' + 1) → Vec k) : Vec (d + k * (m' + 1)) :=
  Fin.append h (fun j => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)

lemma evStack_cons (z : Pt m') (h : Vec d) (c : Fin (m' + 1) → Vec k) :
    evStack z (stackOf h c) = Fin.append h (c 0 + ∑ t : Fin m', (z t : ℝ) • c t.succ) := by
  funext x
  cases x using Fin.addCases with
  | left i =>
    rw [evStack_left]
    simp only [stackOf,Fin.append_left]
  | right i =>
    rw [evStack_right,Fin.sum_univ_succ]
    simp only [stackOf,Fin.append_right,Equiv.symm_apply_apply,stackInt,Fin.cons_zero,
      Fin.cons_succ,Int.cast_one,one_mul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

/-- The inserted map of DS section 3 at a frozen value: the standard
inserted map after the evaluation. -/
def stackInsertion (z : Pt m') (q : ℕ) (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) :
    Signal.Insertion F.G H₀ (d + k * (m' + 1)) :=
  ⟨(DH.expand k q K₀).comp (evStack z),fun _ _ => hi _ _⟩

lemma stackInsertion_apply (z : Pt m') (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (u : Vec (d + k * (m' + 1))) :
    (stackInsertion z q hi).J u = DH.expand k q K₀ (evStack z u) := rfl

lemma stack_compatible (z : Pt m') (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (g : Signal.Pair d k) (hc : ∀ u, F.G.cross (K₀ u) g.1 ∈ H₀) :
    (stackInsertion z q hi).Compatible g :=
  fun _ => hc _

lemma stack_integral {L : ℝ} (h : DH.Param K₀ L) (z : Pt m')
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) :
    (stackInsertion z q hi).Integral q := by
  intro p
  obtain ⟨x,w,hxw⟩ := h.periods (q:=q) (hi:=hi) (evInt z p)
  refine ⟨x,w,?_⟩
  rw [stackInsertion_apply,evStack_int]
  exact hxw

lemma stack_size {L Bz Bd Lz : ℝ} (h : DH.Param K₀ L) (hp : 0 ≤ L)
    (hq : (q:ℝ) ≤ exp L) (hBz : 2*L ≤ Bz) (z : Pt m')
    (hz : 1 + ∑ s, |(z s : ℝ)| ≤ exp Lz) (hB : Bz + Lz ≤ Bd)
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) :
    (stackInsertion z q hi).Size Bd := by
  intro u t ht hu
  have hc : 0 ≤ 1 + ∑ s, |(z s : ℝ)| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun s _ => abs_nonneg _)
  have h1 := (h.bound (q:=q) (hi:=hi) hp hq hBz) (evStack z u)
    ((1 + ∑ s, |(z s : ℝ)|) * t) (mul_nonneg hc ht) (evStack_bound z u hu)
  have hle : exp Bz * ((1 + ∑ s, |(z s : ℝ)|) * t) ≤ exp Bd * t := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    refine (mul_le_mul_of_nonneg_left hz (exp_pos Bz).le).trans ?_
    rw [← exp_add,exp_le_exp]
    exact hB
  exact ⟨fun i => (h1.1 i).trans hle,fun j => (h1.2 j).trans hle⟩

/-- The stacked variable: the horizontal variable; in the first central
copy the constant in the kept variables and the base slopes; in the copy
`t + 1` the change of the slopes for one step of the frozen variable `t`. -/
def stackVar (G : Law d k) (g₁ h : Orbit (m + m') d k) (q : ℕ) (θ : Pt m → Vec d)
    (v : Pt m) (z : Pt m') : Vec (d + k * (m' + 1)) :=
  stackOf ((q:ℝ)⁻¹ • θ v)
    (Fin.cons (twoLower G g₁ h 0 z + ∑ j, (v j : ℝ) • baseSlope G g₁ h j)
      (fun t => ∑ j, (v j : ℝ) • crossSlope G g₁ h j t))

lemma evStack_var (G : Law d k) (g₁ h : Orbit (m + m') d k) (q : ℕ) (θ : Pt m → Vec d)
    (v : Pt m) (z : Pt m') :
    evStack z (stackVar G g₁ h q θ v z) = DH.combine q (θ v) (twoLower G g₁ h v z) := by
  unfold stackVar DH.combine
  rw [evStack_cons]
  congr 1
  funext c
  simp only [Fin.cons_zero,Fin.cons_succ,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  rw [twoLower_stack G g₁ h v z c]
  have e : ∑ t, (z t : ℝ) * ∑ j, (v j : ℝ) * crossSlope G g₁ h j t c =
      ∑ j, (v j : ℝ) * ∑ t, (z t : ℝ) * crossSlope G g₁ h j t c := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  rw [e,add_assoc,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma liftKept_at (e : Orbit m d k) (v : Pt m) (z : Pt m') :
    DH.pointAt (liftKept e) (Fin.append v z) = DH.pointAt e v :=
  congrArg (fun o => DH.pointAt o v) (slice_liftKept e z)

variable {L : ℝ} {gs : Orbit n d k}
  {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}
  {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}

/-- The left factor of the window at a point: the rounded horizontal gap
times the left factor of the `Top` structure. -/
def topLeft
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (v : Pt m) (z : Pt m') : Signal.Pair d k :=
  F.G.prod ((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append v z),0)
    (DH.pointAt T₀.e v)

/-- The stacked variable of the window. -/
def topVar
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (v : Pt m) (z : Pt m') : Vec (d + k * (m' + 1)) :=
  stackVar F.G (topRounded T₀) (topComposed T₀) q T₀.θ v z

/-- DS (5) with the stacked inserted map: at every point of the window the
orbit of the sample has the class of
`left factor * fixed orbit * inserted map (stacked variable) * rational factor`. -/
theorem top_window_formula
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (h₀ : gs.X 0 = 0) (v : Pt m) (z : Pt m') :
    Signal.equivalent F H₀ (DH.pointAt g (Fin.append (W.point v) z))
      ((stackInsertion z q T₀.iso).place (topLeft T₀ v z)
        (DH.pointAt gs (site (windowPath Φ W) (Fin.append v z)))
        (DH.pointAt T₀.r₀ v) (topVar T₀ v z)) := by
  have ht := top_window_round T₀ h₀ v z
  have hx := DH.expanded_formula (G:=F.G) (e:=liftKept (m':=m') T₀.e) (g:=gs)
    (P:=windowPath Φ W) (r₀:=liftKept (m':=m') T₀.r₀) (K₀:=K₀) T₀.positive
    (lift_coords (m':=m') T₀.affine)
    ((gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append v z))
    (fun _ => twoLower F.G (topRounded T₀) (topComposed T₀) v z) (Fin.append v z)
  rw [liftKept_at,liftKept_at] at hx
  have eθ : (fun t => Fin.append v z (Fin.castAdd m' t)) = v :=
    funext fun t => Fin.append_left v z t
  rw [eθ] at hx
  have e1 : (stackInsertion z q T₀.iso).place (topLeft T₀ v z)
      (DH.pointAt gs (site (windowPath Φ W) (Fin.append v z)))
      (DH.pointAt T₀.r₀ v) (topVar T₀ v z) =
      F.G.prod (topLeft T₀ v z)
        (F.G.prod (DH.pointAt gs (site (windowPath Φ W) (Fin.append v z)))
          (F.G.prod (DH.expand k q K₀ (evStack z (topVar T₀ v z)))
            (DH.pointAt T₀.r₀ v))) := rfl
  rw [e1]
  unfold topVar
  rw [evStack_var]
  unfold topLeft
  rw [hx]
  exact ht

end DX
end FourTerm
