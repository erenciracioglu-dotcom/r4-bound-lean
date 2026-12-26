module

public import FourTermBound.DVCXPart

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

/-- Functions of bounded degree along every coordinate line, with
continuous first derivatives in all directions. -/
def LinePoly (f : Vec m → ℝ) (n : ℕ) :=
  ContDiff ℝ 1 f ∧ ∀ (i : Fin m) (x : Vec m),
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t : ℝ, f (x+t • basis i) = p.eval t

namespace LinePoly
variable {k : ℕ} {ι : Type} {F : ι → Vec m → ℝ}

lemma inc (hf : LinePoly f n) (h : n ≤ k) : LinePoly f k := by
  refine ⟨hf.1,fun i x => ?_⟩
  obtain ⟨p,hp,he⟩ := hf.2 i x
  exact ⟨p,hp.trans h,he⟩

lemma const (c : ℝ) : LinePoly (fun _ : Vec m => c) n :=
  ⟨contDiff_const,fun _ _ => ⟨Polynomial.C c,by simp,by simp⟩⟩

lemma coord (j : Fin m) : LinePoly (fun x : Vec m => x j) 1 := by
  refine ⟨by fun_prop,fun i x => ?_⟩
  refine ⟨Polynomial.C (x j) + Polynomial.X * Polynomial.C (basis i j),?_,?_⟩
  · apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  · simp
    exact fun t => mul_comm _ _

lemma add (hf : LinePoly f n) (hg : LinePoly g n) : LinePoly (fun x => f x+g x) n := by
  refine ⟨hf.1.add hg.1,fun i x => ?_⟩
  obtain ⟨p,hp,he⟩ := hf.2 i x
  obtain ⟨q,hq,he'⟩ := hg.2 i x
  exact ⟨p+q,(Polynomial.natDegree_add_le _ _).trans (max_le hp hq),by simp [he,he']⟩

lemma sub (hf : LinePoly f n) (hg : LinePoly g n) : LinePoly (fun x => f x-g x) n := by
  refine ⟨hf.1.sub hg.1,fun i x => ?_⟩
  obtain ⟨p,hp,he⟩ := hf.2 i x
  obtain ⟨q,hq,he'⟩ := hg.2 i x
  exact ⟨p-q,(Polynomial.natDegree_sub_le _ _).trans (max_le hp hq),by simp [he,he']⟩

lemma mul (hf : LinePoly f n) (hg : LinePoly g k) : LinePoly (fun x => f x*g x) (n+k) := by
  refine ⟨hf.1.mul hg.1,fun i x => ?_⟩
  obtain ⟨p,hp,he⟩ := hf.2 i x
  obtain ⟨q,hq,he'⟩ := hg.2 i x
  exact ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [he,he']⟩

lemma cmul (c : ℝ) (hf : LinePoly f n) : LinePoly (fun x => c*f x) n :=
  ((const (n:=0) c).mul hf).inc (by omega)

lemma sum [Fintype ι] (h : ∀ j, LinePoly (F j) n) :
    LinePoly (fun x => ∑ j, F j x) n := by
  refine ⟨ContDiff.sum fun j _ => (h j).1,fun i x => ?_⟩
  choose p hp he using fun j => (h j).2 i x
  exact ⟨∑ j, p j,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => hp j),
    fun t => by simp only [Polynomial.eval_finsetSum,he]⟩

lemma prod [Fintype ι] (h : ∀ j, LinePoly (F j) n) :
    LinePoly (fun x => ∏ j, F j x) (Fintype.card ι*n) := by
  refine ⟨contDiff_prod fun j _ => (h j).1,fun i x => ?_⟩
  choose p hp he using fun j => (h j).2 i x
  refine ⟨∏ j, p j,(Polynomial.natDegree_prod_le _ _).trans ?_,
    fun t => by simp only [Polynomial.eval_prod,he]⟩
  simpa using (sum_le_sum (s:=univ) fun j _ => hp j)
end LinePoly

end CX
end FourTerm
