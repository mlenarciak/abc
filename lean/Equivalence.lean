import Reverse
import TriangleForward

theorem Triangle.classicalABC_iff : Iut.ClassicalABC ↔ Triangle.Criterion :=
  ⟨TriangleForward.of_abc, Triangle.to_abc⟩

#print axioms Triangle.classicalABC_iff
