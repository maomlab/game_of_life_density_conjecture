import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2944–3007 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2944 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2945 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2946 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2947 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2948 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2949 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2950 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2951 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2952 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2953 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2954 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2955 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2956 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2957 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2958 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2959 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2960 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2961 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2962 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2963 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2964 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2965 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2966 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2967 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2968 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2969 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2970 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2971 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2972 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2973 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2974 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2975 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2976 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2977 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2978 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2979 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2980 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2981 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2982 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2983 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2984 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2985 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2986 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2987 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2988 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2989 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2990 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2991 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2992 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2993 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2994 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2995 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2996 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2997 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2998 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2999 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3000 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3001 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3002 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3003 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3004 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3005 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3006 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3007 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
