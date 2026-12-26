module

public import FourTermBound.DVXCubeLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

section corners
variable {n : ℕ}

/-- The product of a function over the corners of a parallelogram, with the
two inner corners conjugated. -/
def quadTerm (f : Pt n → ℂ) (t : Pt n × Pt n × Pt n) : ℂ :=
  f t.1 * conj (f t.2.1) * conj (f t.2.2) * f (t.2.1 + t.2.2 - t.1)

/-- The product of a function over the eight corners of a 3-cube, with the
usual conjugations. The cube is given by a parallelogram and the corner
opposite to its first corner on the parallel face. -/
def octTerm (f : Pt n → ℂ) (q : (Pt n × Pt n × Pt n) × Pt n) : ℂ :=
  f q.1.1 * conj (f q.1.2.1) * conj (f q.1.2.2) * f (q.1.2.1 + q.1.2.2 - q.1.1) *
    (conj (f q.2) *
      (f (q.2 + (q.1.2.1 - q.1.1)) * f (q.2 + (q.1.2.2 - q.1.1)) *
        conj (f (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1)))))

/-- The 3-cubes with all eight corners in `S`, in corner form. -/
def octs (S : Finset (Pt n)) : Finset ((Pt n × Pt n × Pt n) × Pt n) :=
  (quads S ×ˢ S).filter fun q =>
    q.2 + (q.1.2.1 - q.1.1) ∈ S ∧ q.2 + (q.1.2.2 - q.1.1) ∈ S ∧
      q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1) ∈ S

lemma mem_octs {S : Finset (Pt n)} {q : (Pt n × Pt n × Pt n) × Pt n} :
    q ∈ octs S ↔ (q.1 ∈ quads S ∧ q.2 ∈ S) ∧
      (q.2 + (q.1.2.1 - q.1.1) ∈ S ∧ q.2 + (q.1.2.2 - q.1.1) ∈ S ∧
        q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1) ∈ S) := by
  rw [octs,mem_filter,mem_product]

end corners

lemma lift_shift_sum (I : Box) (g : Pt I.n → ℂ) (Φ : Padded I → ℂ) (v : Padded I) :
    ∑ h, lift I g (v + h) * Φ (v + h) = ∑ e ∈ I.sites, g e * Φ (pad I e) :=
  (Equiv.sum_comp (Equiv.addLeft v) (fun u => lift I g u * Φ u)).trans (lift_sum I g Φ)

lemma near_range (I : Box) {a b e : Pt I.n} (ha : a ∈ I.sites) (hb : b ∈ I.sites)
    (he : e ∈ I.sites) :
    ∀ i, -(I.H i : ℤ) < (e + (b - a)) i ∧ (e + (b - a)) i < 2 * (I.H i : ℤ) := by
  intro i
  have h1 := (I.mem _).mp ha i
  have h2 := (I.mem _).mp hb i
  have h3 := (I.mem _).mp he i
  simp only [Pi.add_apply,Pi.sub_apply]
  omega

/-- The sum over the fourth direction, for a fixed parallelogram of the box. -/
lemma cube_inner (I : Box) (f : Pt I.n → ℂ) {a b c d : Pt I.n} (ha : a ∈ I.sites)
    (hb : b ∈ I.sites) (hc : c ∈ I.sites) (hd : d ∈ I.sites) :
    ∑ h, conj (lift I f (pad I a + h)) * lift I f (pad I b + h) *
        lift I f (pad I c + h) * conj (lift I f (pad I d + h)) =
    ∑ e ∈ I.sites, conj (f e) *
      ((if e + (b - a) ∈ I.sites then f (e + (b - a)) else 0) *
       (if e + (c - a) ∈ I.sites then f (e + (c - a)) else 0) *
       conj (if e + (d - a) ∈ I.sites then f (e + (d - a)) else 0)) := by
  have h1 : ∀ h : Padded I,
      conj (lift I f (pad I a + h)) * lift I f (pad I b + h) *
        lift I f (pad I c + h) * conj (lift I f (pad I d + h)) =
      lift I (fun x => conj (f x)) (pad I a + h) *
        (lift I f (pad I a + h + pad I (b - a)) * lift I f (pad I a + h + pad I (c - a)) *
          conj (lift I f (pad I a + h + pad I (d - a)))) := by
    intro h
    have eb : pad I a + h + pad I (b - a) = pad I b + h := by
      rw [map_sub]
      abel
    have ec : pad I a + h + pad I (c - a) = pad I c + h := by
      rw [map_sub]
      abel
    have ed : pad I a + h + pad I (d - a) = pad I d + h := by
      rw [map_sub]
      abel
    rw [eb,ec,ed,lift_conj I f (pad I a + h)]
    ring
  refine (sum_congr rfl (fun h _ => h1 h)).trans ((lift_shift_sum I (fun x => conj (f x))
    (fun u => lift I f (u + pad I (b - a)) * lift I f (u + pad I (c - a)) *
      conj (lift I f (u + pad I (d - a)))) (pad I a)).trans (sum_congr rfl fun e he => ?_))
  show conj (f e) * (lift I f (pad I e + pad I (b - a)) * lift I f (pad I e + pad I (c - a)) *
    conj (lift I f (pad I e + pad I (d - a)))) = _
  rw [← map_add,← map_add,← map_add,lift_at I f (near_range I ha hb he),
    lift_at I f (near_range I ha hc he),lift_at I f (near_range I ha hd he)]

/-- The weight of a parallelogram in the 3-cube sum of a zero extension. -/
def cubeW (I : Box) (f : Pt I.n → ℂ) (t : Pt I.n × Pt I.n × Pt I.n) (h : Padded I) : ℂ :=
  conj (lift I f (pad I t.1 + h)) * lift I f (pad I t.2.1 + h) *
    lift I f (pad I t.2.2 + h) * conj (lift I f (pad I (t.2.1 + t.2.2 - t.1) + h))

def cubeR (I : Box) (f : Pt I.n → ℂ) (t : Pt I.n × Pt I.n × Pt I.n) (e : Pt I.n) : ℂ :=
  conj (f e) *
    ((if e + (t.2.1 - t.1) ∈ I.sites then f (e + (t.2.1 - t.1)) else 0) *
     (if e + (t.2.2 - t.1) ∈ I.sites then f (e + (t.2.2 - t.1)) else 0) *
     conj (if e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites then
       f (e + (t.2.1 + t.2.2 - t.1 - t.1)) else 0))

/-- The 3-cube sum of a zero extension is the sum over the 3-cubes of the
box: zero extension to the padded group creates no cubes. -/
theorem cube_lift (I : Box) (f : Pt I.n → ℂ) :
    cubeSum (lift I f) = (∑ q ∈ octs I.sites, octTerm f q).re := by
  have h1 : ∀ h : Padded I,
      square (diff (lift I f) h) (fun x => conj (diff (lift I f) h x))
        (fun x => conj (diff (lift I f) h x)) (diff (lift I f) h) =
      ∑ t ∈ quads I.sites, quadTerm f t * cubeW I f t h := by
    intro h
    rw [square_diff_lift]
    refine sum_congr rfl fun t _ => ?_
    simp only [quadTerm,cubeW,map_mul,Complex.conj_conj]
    ring
  have h2 : ∀ t ∈ quads I.sites, ∑ h, cubeW I f t h = ∑ e ∈ I.sites, cubeR I f t e := by
    intro t ht
    obtain ⟨⟨ha,hb,hc⟩,hd⟩ := mem_quads.mp ht
    exact cube_inner I f ha hb hc hd
  have h3 : ∀ (t : Pt I.n × Pt I.n × Pt I.n) (e : Pt I.n),
      quadTerm f t * cubeR I f t e =
      if e + (t.2.1 - t.1) ∈ I.sites ∧ e + (t.2.2 - t.1) ∈ I.sites ∧
          e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites then octTerm f (t,e) else 0 := by
    intro t e
    unfold cubeR octTerm quadTerm
    by_cases c1 : e + (t.2.1 - t.1) ∈ I.sites <;>
    by_cases c2 : e + (t.2.2 - t.1) ∈ I.sites <;>
    by_cases c3 : e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites <;>
    simp only [c1,c2,c3,↓reduceIte,and_self,and_true,and_false,
      mul_zero,zero_mul,map_zero]
  unfold cubeSum
  rw [← Complex.re_sum]
  congr 1
  rw [sum_congr rfl (fun h _ => h1 h),sum_comm]
  unfold octs
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum,h2 t ht,mul_sum]
  exact sum_congr rfl fun e _ => h3 t e

end DX
end FourTerm
