import numpy as np,sys
np.load(sys.argv[1])['mu'].tofile(sys.argv[2])
